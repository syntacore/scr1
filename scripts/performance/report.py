def write(out, rows, tests):
    benchmarks = [r for r in rows if r["imem_pattern"] == r["dmem_pattern"] == "FFFFFFFF"]
    lines = ["# SCR1 static branch prediction", "",
             f"MAX/AHB, RV32IMC, TRACE=0. All {tests} applicable tests passed in each measured mode. "
             "The manifest identifies the source, compiler, simulator and frozen ELF/HEX images. "
             "The functional directory records each testbench verdict and retirement checksum.", "",
             "Cycle counts cover the core clock edges strictly between the two retired marker NOPs. "
             "The monitor checks both CSR deltas, and each deterministic measurement runs twice. "
             "Architectural trace digests cover retirement PCs, successors, GPR writeback and accepted stores. "
             "CoreMark CRCs and Dhrystone final values are checked separately.", "",
             "| Workload | Mode | Cycles | Retired | Direction errors | Wrong next PC | Speedup vs OFF |",
             "|---|---|---:|---:|---:|---:|---:|"]
    for row in benchmarks:
        lines.append(f"| {row['workload']} | {row['mode']} | {row['cycles']} | {row['instret']} | "
                     f"{row['direction_errors']} | {row['next_pc_errors']} | {row['speedup']:.3f}× |")
    jal = [r for r in benchmarks if r["mode"] == "BTFNT_JAL"]
    if jal:
        lines += ["", "## Incremental effect of predicting direct jumps", "",
                  "| Workload | Speedup vs BTFNT | Direct predictions | Wrong direct targets | Direct coverage |",
                  "|---|---:|---:|---:|---:|"]
        for r in jal:
            speedup = "N/A" if r["speedup_vs_btfnt"] is None else f"{r['speedup_vs_btfnt']:.3f}×"
            coverage = "N/A" if r["direct_coverage"] is None else f"{r['direct_coverage']:.1f}%"
            lines.append(f"| {r['workload']} | {speedup} | {r['direct_predictions']} | {r['direct_errors']} | {coverage} |")
    for row in benchmarks:
        if row["mode"] in ("AT", "BTFNT") and row["workload"] in ("coremark", "dhrystone21", "nested"):
            base = next(r for r in benchmarks if r["mode"] == "OFF" and r["workload"] == row["workload"])
            lines.append(f"\n{row['workload']} used {row['cycles'] - base['cycles']:+,} cycles with {row['mode']}. "
                         f"Late branch corrections numbered {row['recoveries']:,}, compared with "
                         f"{base['ordinary_branches']:,} ordinary taken redirects in OFF. "
                         f"Discarded IMEM responses changed from {base['discarded']:,} to {row['discarded']:,}.")
    lines += ["", "Speedup is OFF cycles divided by measured cycles. Recovery latency spans the late redirect "
              "for a conditional branch or direct jump through the first accepted target instruction. "
              "Recovery occupancy includes ordinary redirects and memory stalls. The predicted_recovery_cycles "
              "column counts only cycles following corrections of valid predictions. "
              "OFF uses ordinary taken redirects. Virtual ANT is calculated from retired outcomes.",
              "", "CoreMark uses one iteration. Its CRCs qualify the workload for cycle comparisons. "
              "This run is shorter than the official ten-second CoreMark minimum. "
              "Dhrystone uses 500 iterations. Normalized scores use the measured core cycles.",
              "", "Pristine and OFF include timed output when comparing whole-test retirement timing. "
              "Cross-mode benchmark comparisons use the marked regions because printed timers vary by mode.",
              "", "Random memory tests use the Verilator seed for the AHB model’s $random calls. "
              "A new simulator process starts each case. Different request streams can experience different stalls.",
              "", "Results describe RTL cycle counts. Physical timing, area and power were not measured."]
    (out/"report.md").write_text("\n".join(lines)+"\n")
