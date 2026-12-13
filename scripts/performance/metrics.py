def ratio(numerator, denominator):
    return numerator / denominator if denominator else None


def metrics(row):
    c, b = row["conditional"], row["redirects"]
    p, md, mn = c["predictions"], c["direction_errors"], c["next_pc_errors"]
    cycles, instret = row["cycles"], row["instret"]
    return dict(cycles=cycles, instret=instret, cpi=cycles/instret, ipc=instret/cycles,
                branch_frequency=100*c["total"]/instret, predictions=p,
                direction_accuracy=ratio(100*(p-md), p), next_pc_accuracy=ratio(100*(p-mn), p),
                direction_mpki=1000*md/instret if p else None,
                next_pc_mpki=1000*mn/instret if p else None,
                ant_direction_mpki=1000*row["oracle"]["ANT"]["direction_errors"]/instret,
                recoveries=b["late_conditional_recovery"], ordinary_branches=b["ordinary_conditional"],
                recovery_latency=ratio(row["recovery"]["latency_sum"], row["recovery"]["completed"]),
                discarded=row["discarded_responses"], imem_requests=row["imem_requests"],
                ifu_starvation=row["ifu_starvation_cycles"], exu_stalls=row["exu_stall_cycles"])


def compare(base, row):
    for field in ("binary_sha256", "elf_sha256", "config", "bus", "roi_id", "seed",
                  "imem_pattern", "dmem_pattern", "commit_trace_sha256", "instret"):
        if base[field] != row[field]:
            raise ValueError(f"{row['workload']} differs in {field}")
    speedup = base["cycles"] / row["cycles"]
    return dict(speedup=speedup, cycle_reduction=100*(1-1/speedup), performance_increase=100*(speedup-1))
