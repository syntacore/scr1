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
    """Return instruction class, length and signed conditional displacement."""
    if ins & 3 != 3:
        op = ins >> 13 & 7
        if ins & 3 == 1 and op in (6, 7):
            bits = [(12, 8), (11, 4), (10, 3), (6, 7), (5, 6), (4, 2), (3, 1), (2, 5)]
            imm = sum(((ins >> src) & 1) << dst for src, dst in bits)
            return "conditional", 2, (imm ^ 256) - 256
        if ins & 3 == 1 and op in (1, 5):
            return "direct", 2, 0
        if (ins & 0xe07f) == 0x8002 and (ins >> 7 & 31):
            return "indirect", 2, 0
        return "other", 2, 0
    opcode = ins & 127
    if opcode == 0x63 and (ins >> 12 & 7) in (0, 1, 4, 5, 6, 7):
        imm = ((ins >> 31) << 12) | ((ins >> 7 & 1) << 11) | ((ins >> 25 & 63) << 5) | (ins >> 7 & 30)
        return "conditional", 4, (imm ^ 4096) - 4096
    return {0x6f: "direct", 0x67: "indirect"}.get(opcode, "other"), 4, 0


def verify_trace(path, elf, mode, counters, sites=None):
    text = load_text(elf)
    cache = {}
    counts = Counter()
    digest = hashlib.sha256()
    errors = {p: dict(direction_errors=0, next_pc_errors=0) for p in ("ANT", "AT", "BTFNT")}
    expected_pc = None
    active = mode in ("AT", "BTFNT")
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
            if bool(int(b)) != conditional or bool(int(v)) != (active and conditional):
                raise ValueError(f"Prediction coverage or decode mismatch at {pc_hex}")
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
                if policy == mode and (bool(int(p)) != direction or int(pred, 16) != (target if direction else seq)):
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
        for key in errors[mode]:
            if errors[mode][key] != counters[key]:
                raise ValueError(f"{mode} {key} differs from oracle")
    return errors, digest.hexdigest()
