"""Decode the immutable ELF at the architectural retirement PC (RV32IMC/MAX)."""
from collections import Counter
import hashlib
import struct


def load_text(path):
    data = path.read_bytes()
    if data[:6] != b"\x7fELF\x01\x01":
        raise ValueError(f"{path} requires a little-endian ELF32 image")
    phoff, = struct.unpack_from("<I", data, 28)
    size, count = struct.unpack_from("<HH", data, 42)
    text = {}
    for i in range(count):
        kind, offset, addr, _, length, _, flags, _ = struct.unpack_from("<8I", data, phoff + i * size)
        if kind == 1 and flags & 1:
            for j in range(0, length - 1, 2):
                text[addr + j] = int.from_bytes(data[offset+j:offset+j+4], "little")
    return text


def decode(ins):
    """Return instruction class, length and signed PC-relative displacement."""
    if ins & 3 != 3:
        op = ins >> 13 & 7
        if ins & 3 == 1 and op in (6, 7):
            bits = [(12, 8), (11, 4), (10, 3), (6, 7), (5, 6), (4, 2), (3, 1), (2, 5)]
            imm = sum(((ins >> src) & 1) << dst for src, dst in bits)
            return "conditional", 2, (imm ^ 256) - 256
        if ins & 3 == 1 and op in (1, 5):
            bits = [(12, 11), (11, 4), (10, 9), (9, 8), (8, 10), (7, 6),
                    (6, 7), (5, 3), (4, 2), (3, 1), (2, 5)]
            imm = sum(((ins >> src) & 1) << dst for src, dst in bits)
            return "direct", 2, (imm ^ 2048) - 2048
        if (ins & 0xe07f) == 0x8002 and (ins >> 7 & 31):
            return "indirect", 2, 0
        return "other", 2, 0
    opcode = ins & 127
    if opcode == 0x63 and (ins >> 12 & 7) in (0, 1, 4, 5, 6, 7):
        imm = ((ins >> 31) << 12) | ((ins >> 7 & 1) << 11) | ((ins >> 25 & 63) << 5) | (ins >> 7 & 30)
        return "conditional", 4, (imm ^ 4096) - 4096
    if opcode == 0x6f:
        imm = ((ins >> 31) << 20) | (ins & 0xff000) | ((ins >> 20 & 1) << 11) | ((ins >> 21 & 1023) << 1)
        return "direct", 4, (imm ^ 1048576) - 1048576
    return ("indirect" if ins & 0x707f == 0x67 else "other"), 4, 0


def conditional_policy(mode):
    return "BTFNT" if mode == "BTFNT_JAL" else mode


def verify_trace(path, elf, mode, counters, sites=None):
    text = load_text(elf)
    cache = {}
    counts = Counter()
    digest = hashlib.sha256()
    errors = {p: dict(direction_errors=0, next_pc_errors=0) for p in ("ANT", "AT", "BTFNT")}
    expected_pc = None
    branch_policy = conditional_policy(mode)
    active = branch_policy in ("AT", "BTFNT")
    with path.open() as stream:
        for line in stream:
            if line.startswith("S "):
                digest.update(line.encode())
                continue
            tag, cycle, pc_hex, b, t, nxt, v, p, pred, rd, wb = line.split()
            pc, successor = int(pc_hex, 16), int(nxt, 16)
            if tag != "R" or (expected_pc is not None and pc != expected_pc):
                raise ValueError(f"Discontinuous ROI trace at {pc_hex}")
            expected_pc = successor
            counts["instret"] += 1
            if pc not in cache:
                cache[pc] = decode(text[pc])
            kind, length, delta = cache[pc]
            counts[kind] += 1
            digest.update(f"{pc_hex} {nxt} {rd} {wb}\n".encode())
            conditional = kind == "conditional"
            predict_jump = mode == "BTFNT_JAL" and kind == "direct"
            if bool(int(b)) != conditional or bool(int(v)) != ((active and conditional) or predict_jump):
                raise ValueError(f"Prediction coverage or decode mismatch at {pc_hex}")
            if kind == "direct":
                ins = text[pc]
                link_rd = int((ins >> 13 & 7) == 1) if length == 2 else (ins >> 7 & 31)
                link = (pc + length) & 0xffffffff if link_rd else 0
                target = (pc + delta) & 0xffffffff
                if successor != target or int(rd) != link_rd or int(wb, 16) != link:
                    raise ValueError(f"Incorrect direct jump target or link at {pc_hex}")
                if predict_jump and (p != "1" or int(pred, 16) != target):
                    raise ValueError(f"Incorrect direct jump prediction at {pc_hex}")
                counts["direct_predictions"] += int(v)
            if not conditional:
                continue
            taken = bool(int(t))
            counts["taken"] += taken
            target, seq = (pc + delta) & 0xffffffff, (pc + length) & 0xffffffff
            if successor != (target if taken else seq):
                raise ValueError(f"Incorrect branch successor at {pc_hex}")
            for policy, direction in (("ANT", False), ("AT", True), ("BTFNT", delta < 0)):
                errors[policy]["direction_errors"] += direction != taken
                errors[policy]["next_pc_errors"] += (target if direction else seq) != successor
                if policy == branch_policy and (bool(int(p)) != direction or int(pred, 16) != (target if direction else seq)):
                    raise ValueError(f"Incorrect {mode} metadata at {pc_hex}")
            if sites is not None and pc in sites:
                site = sites[pc]
                site["retired"] += 1
                site["taken"] += taken
                site["btfnt_errors"] += taken != (delta < 0)
    for key in ("instret", "conditional", "taken", "direct", "indirect"):
        if counts[key] != counters[key]:
            raise ValueError(f"{key} differs between ELF trace and monitor")
    if active:
        for key in errors[branch_policy]:
            if errors[branch_policy][key] != counters[key]:
                raise ValueError(f"{mode} {key} differs from oracle")
    if mode == "BTFNT_JAL" and (counts["direct_predictions"] != counters["direct_predictions"] or counters["direct_errors"]):
        raise ValueError("Direct jump counters differ from ELF trace")
    return errors, digest.hexdigest()
