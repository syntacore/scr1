"""Strictly validate the stock testbench and monitor output."""
import re

FIELDS = """cycles instret conditional taken backward backward_taken predictions direction_errors
next_pc_errors direct indirect early recovery ordinary_branch system imem_requests discarded_responses
ifu_starvation_cycles exu_stall_cycles backpressure mcycle_delta minstret_delta cycle_start""".split()
BUS_FIELDS = """ordinary_direct ordinary_indirect completed censored latency_sum active_union_cycles
instret_start cycle_stop instret_stop""".split()


def parse_log(log, results, expected, mode):
    statuses = [row.split() for row in results.splitlines()]
    names = [row[0] for row in statuses]
    if sorted(names) != sorted(expected) or any(row[1:] != ["OK", "PASS"] for row in statuses):
        raise ValueError("Missing, duplicate, unexpected or failing test in test_results.txt")
    stats = {}
    signatures = {}
    buses = {}
    eligible = {}
    jumps = {}
    for line in log.splitlines():
        if line.startswith("PERF "):
            _, name, *values = line.split()
            if len(values) != len(FIELDS) + 2 or name in stats:
                raise ValueError("Invalid or repeated PERF snapshot")
            stats[name] = dict(zip(FIELDS, map(int, values[:-2]), strict=True))
            stats[name].update(commit_hash=values[-2], timing_hash=values[-1])
        elif line.startswith("PERF_SIGNATURE "):
            _, name, length, checksum = line.split()
            if name in signatures or int(length) <= 0:
                raise ValueError(f"Invalid signature for {name}")
            signatures[name] = dict(signature_bytes=int(length), signature_hash=checksum)
        elif line.startswith("PERF_ELIGIBLE "):
            _, name, count, taken, *btfnt_errors = line.split()
            if name in eligible:
                raise ValueError("Repeated eligibility snapshot")
            eligible[name] = dict(eligible=int(count), eligible_taken=int(taken))
            if btfnt_errors:
                errors, = btfnt_errors
                eligible[name]["eligible_btfnt_errors"] = int(errors)
        elif line.startswith("PERF_DIRECT "):
            _, name, *values = line.split()
            if name in jumps:
                raise ValueError("Repeated direct jump snapshot")
            fields = ("direct_eligible", "direct_predictions", "direct_errors", "direct_recoveries", "predicted_recovery_cycles")
            jumps[name] = dict(zip(fields, map(int, values), strict=True))
        elif line.startswith("PERF_BUS "):
            _, name, *values = line.split()
            if name in buses:
                raise ValueError("Repeated PERF_BUS snapshot")
            buses[name] = dict(zip(BUS_FIELDS, map(int, values), strict=True))
    if sorted(stats) != sorted(expected) or not (stats.keys() == buses.keys() == eligible.keys()):
        raise ValueError("Missing ROI snapshot")
    if (jumps or mode == "BTFNT_JAL") and jumps.keys() != stats.keys():
        raise ValueError("Missing direct jump snapshot")
    for name, row in stats.items():
        row.update(buses[name], **eligible[name], **jumps.get(name, {}))
        if name.startswith(("arch_", "compliance_")):
            row.update(signatures[name])
        if any(v < 0 for v in row.values() if isinstance(v, int)):
            raise ValueError(f"Negative counter for {name}")
        b, t, back, bt = (row[k] for k in ("conditional", "taken", "backward", "backward_taken"))
        p, md, mn = (row[k] for k in ("predictions", "direction_errors", "next_pc_errors"))
        full_btfnt_errors = (back - bt) + (t - bt)
        if row["eligible"] == b and row.get("eligible_btfnt_errors", full_btfnt_errors) != full_btfnt_errors:
            raise ValueError(f"BTFNT eligibility and branch profile disagree for {name}")
        expected_errors = 0
        if mode == "AT":
            expected_errors = row["eligible"] - row["eligible_taken"]
        elif mode in ("BTFNT", "BTFNT_JAL"):
            expected_errors = row["eligible_btfnt_errors"]
        if not (row["cycles"] > 0 and row["instret"] > 0 and 0 <= bt <= min(back, t)
                and t - bt <= b - back and b + row["direct"] + row["indirect"] <= row["instret"]
                and 0 <= mn <= md <= p <= row["eligible"] <= b
                and row["eligible_taken"] <= min(row["eligible"], t)
                and p == (row["eligible"] if mode in ("AT", "BTFNT", "BTFNT_JAL") else 0)
                and md == expected_errors):
            raise ValueError(f"Inconsistent {mode} counters for {name}")
        if jumps:
            eligible_j = row["direct_eligible"]
            predicted_j = row["direct_predictions"]
            if (eligible_j > row["direct"] or predicted_j != (eligible_j if mode == "BTFNT_JAL" else 0)
                    or row["direct_errors"] or row["direct_recoveries"]
                    or row["ordinary_direct"] > row["direct"] - predicted_j
                    or row["predicted_recovery_cycles"] > row["active_union_cycles"]):
                raise ValueError(f"Inconsistent {mode} direct jump or recovery counters for {name}")
    return stats


def validate_benchmark(name, log):
    if name == "coremark":
        expected = {"seedcrc": "e9f5", "crclist": "e714", "crcmatrix": "1fd7",
                    "crcstate": "8e3a", "crcfinal": "e714"}
        for label, value in expected.items():
            if not re.search(rf"{label}\s*:\s*0x{value}\b", log):
                raise ValueError(f"CoreMark {label} failed")
        if not re.search(r"Iterations\s*:\s*1\b", log):
            raise ValueError("CoreMark iteration count changed")
        if any("Must execute for at least 10 secs" not in msg for msg in re.findall("ERROR!.*", log)):
            raise ValueError("CoreMark validation failed")
    if name == "dhrystone21":
        pairs = re.findall(r"^\s*([\w\[\]]+):[ \t]+([^\n]+)\n\s*should be:\s*([^\n]+)", log, re.M)
        if len(pairs) != 22 or "500 runs through Dhrystone" not in log:
            raise ValueError("Incomplete Dhrystone validation")
        pointers = []
        for field, measured, expected in pairs:
            if field == "Ptr_Comp":
                pointers.append(measured.strip())
            elif measured.strip() != ("510" if field == "Arr_2_Glob[8][7]" else expected.strip()):
                raise ValueError(f"Dhrystone {field} differs from expected value")
        if len(set(pointers)) != 1 or len(pointers) != 2:
            raise ValueError("Dhrystone pointer check failed")
