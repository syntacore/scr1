# SCR1 — автоматизированное тестирование статических BPU и графики

## 1. Цель и обязательный порядок

Создать воспроизводимый pipeline, который одной командой проверяет корректность и измеряет производительность OFF, AT, BTFNT и BTFNT_JAL. OFF — контрольная группа, без неё нельзя оценивать эффект BPU. Виртуальный ANT рассчитывается из исходов условных ветвей OFF и не является отдельной RTL-сборкой. Сначала реализовать измерения и сохранить pristine baseline, затем реализовать 01 → 02 → 03 и повторить измерения. Не менять тесты между сравниваемыми режимами. Отрицательные результаты публиковать наравне с положительными.

## 2. Структура и интерфейс инструментов

```text
scripts/performance/
  run.py                 # orchestration, build, run, archive
  config.toml            # matrix, timeouts, paths, flags, seeds
  parse.py               # strict parsing & validation
  oracle.py              # reference decode and prediction
  metrics.py             # derived metrics, paired comparisons
  plots.py               # charts, PNG/SVG
  report.py              # Markdown summary with provenance
  tests/                 # pytest, fixtures with known results
src/tb/scr1_perf_monitor.sv
sim/tests/benchmarks/branch_prediction/
results/bpu/<run_id>/
  manifest.json
  raw/<mode>/<config>/<workload>/<seed>/
  metrics.csv
  comparisons.csv
  plots/
  report.md
```

Python 3.11+ (stdlib, pandas, matplotlib, pytest; pin dependencies in requirements file). CLI (new, not existing):

```bash
python -m scripts.performance.run --suite baseline --output results/bpu/baseline
python -m scripts.performance.run --suite smoke
python -m scripts.performance.run --suite full --modes OFF AT BTFNT BTFNT_JAL
python -m scripts.performance.run --suite memory
python -m scripts.performance.plots --input results/bpu/<run_id>
```

Implement `--help`, `--dry-run`, `--resume` (only matching manifest/hash), `--seed`, `--timeout`, `--jobs` (isolated build dirs only), `--output`. Return nonzero on any failed/missing required test, invalid measurements or plot generation failure. Keep failed raw artifacts and mark status, never replace missing values by zero. No network downloads during measured runs.

## 3. Repository preparation and build

Official reference: https://github.com/syntacore/scr1/blob/master/README.md and https://github.com/syntacore/scr1/blob/master/Makefile.

```bash
git submodule update --init --recursive
git rev-parse HEAD
git submodule status --recursive
verilator --version
riscv64-unknown-elf-gcc --version
make clean
make run_verilator CFG=MAX BUS=AHB TRACE=0 \
  TARGETS="hello isr_sample riscv_isa riscv_arch riscv_compliance"
make clean
make run_verilator CFG=MAX BUS=AHB TRACE=0 \
  TARGETS="coremark dhrystone21" imem_pattern=FFFFFFFF dmem_pattern=FFFFFFFF
```

These are upstream Makefile parameters; `BPU`, `PERF_MONITOR`, `PERF_SEED` and ROI support are new interfaces to implement. Check actual toolchain prefix and prerequisites; do not hardcode a toolchain path. `TRACE=1` is diagnostic only; default performance runs TRACE=0. Upstream `build/<SIM_CFG>/test_results.txt` is functional status, not a performance report. Archive all build/run artifacts before `make clean`. Build directories must include mode and relevant config or use independent worktrees. Never run `make clean` concurrently in a shared tree.

Pin pristine commit and submodules; run baseline with unchanged synthesizable RTL (simulation-only instrumentation allowed, documented in diff). Save Git SHA, dirty diff/hash, tool versions, actual compiler flags, simulator command, config, clock/ROI settings and seed. Baseline OFF after integration must match pristine cycles and architecture; compare pristine vs OFF explicitly. Build software once per ISA/config/compiler/iteration set and reuse exact ELF/HEX images for all modes. Inspect upstream software build/test-list mechanisms and add a reuse path if needed; verify SHA256 of actual loaded image, ELF and input files before comparison. Do not silently compare recompiled binaries. Use same memory initialization and deterministic inputs. Fix benchmark iteration counts before first measured run; no auto-adaptive iterations. Check timeout sufficient for benchmark; treat timeout as FAIL, not zero cycles.

## 4. Measurement monitor (simulation only)

### 4.1 Existing sources

Read `src/core/pipeline/scr1_pipe_csr.sv`, `scr1_pipe_exu.sv`, `scr1_pipe_ifu.sv`, `scr1_pipe_top.sv`, `scr1_tracelog.sv`, and `src/tb/scr1_top_tb_runtests.sv`. SCR1 already has mcycle/minstret (verify enable conditions in selected config). Do not implement new architectural CSR or HPM. Use a simulation-only monitor with explicit port connections or bind; check simulator support and actual hierarchy for AHB/AXI. Suggested signals below are source landmarks, not a guaranteed drop-in hierarchical path.

- cycles: delta of existing mcycle, cross-check with monitor ticks at core clock; gated clock, sleep and count enable semantics must be documented. For workloads with clock gating, separately record elapsed ungated clock cycles if relevant. Use elapsed core clock cycles consistently for speedup.
- instructions: delta of minstret, cross-check retirement event `exu2csr_instret_no_exc_o` (one event per completed instruction, no exception). Check counter enable and writes by tests; use independent event count if CSR changes within ROI.
- branch: retirement AND `exu_queue.branch_req`; actual taken = `branch_taken`; signed immediate from decoded command or validated instruction. Capture PC `pc_curr_ff`, actual branch target `jb_new_pc`, fallthrough `inc_pc`. Observe values before register updates at edge; confirm via waveform that they correspond to retirement.
- direct vs indirect jump: architectural decoded class, not merely `jump_req`. If distinction absent expose simulation-only signal or carry class as metadata. Do not count unretired or wrong-path instructions.
- prediction: new metadata from 01, same retired instruction. Separate direction mismatch and next-PC mismatch; count valid only for eligible executed class. Include `eligible` counters separately from total class count (alignment, debug exclusions).
- redirects: separate early prediction redirect, late conditional recovery, late direct jump recovery, ordinary nonpredicted conditional/direct/indirect redirect, and non-control system redirects. Observe actual accepted event, not stalled request repeatedly. `q_flush_req` includes stop and other events; do not label every flush as misprediction.
- IMEM: accepted transactions at req/ack; discarded responses by actual discard event, not merely discard request. Wrong-path fetch counts only if tracked provenance of accepted transactions; otherwise omit as unsupported and report discarded responses.
- stalls: IFU starvation when consumer needs instruction and IFU has no valid instruction, distinguish downstream backpressure (valid && !ready). EXU stalls based on valid instruction unable to complete; exclude reset/stop/sleep or classify separately. Counts may overlap; never sum as disjoint CPI components.

Use unsigned 64-bit counters, reset at ROI start, accumulate once per edge. Use clocking block or deterministic pre-NBA sampling, with final snapshot after the last included event. On reset mid-ROI invalidate run unless specifically testing reset. Guard monitors with simulation defines and ensure no synthesized logic.

### 4.2 Measurement boundaries (ROI)

Measure benchmark hot region rather than initialization/printf. CoreMark port uses timer start/stop; Dhrystone has analogous measurement region. Inspect actual source of both (`sim/tests/benchmarks/coremark/core_portme.c`, `sim/tests/benchmarks/dhrystone21/` and dependencies). Stock timers may use `rdtime` and fixed frequency constants, not mcycle. Do not equate timer ticks with cycles.

Implement explicit ROI markers as unique assembly labels at chosen instruction boundaries in common benchmark sources, shared by every mode. Keep them from being optimized away/duplicated (noinline if needed, compiler barrier, inspect disassembly). Resolve addresses with ELF symbols; monitor on architectural retirement, not speculative fetch. Use half-open interval: start-marker retirement excluded, stop-marker retirement excluded; cycles measured between corresponding clock edges, with documented off-by-one convention. Prefer a start and end marker of identical simple instruction kind; test interval on small known sequence and ensure metrics match definition. Record raw boundary cycle/instret snapshots plus independent counted instructions; explain any fixed boundary difference. Require exactly one start/end pair per measured invocation or explicitly aggregate repeated regions. Fail missing/reversed/nested markers. No UART printing or counter reads in hot path unless common overhead documented. For pristine baseline use same marked binary. Functional regressions can use whole-test bounds from testbench instead; never mix with hot-region metrics. Store `roi_id` and hashes.

### 4.3 Recovery latency

Measure each accepted late correction cycle t0 to first delivery of the correct target instruction into EXU at t1 (handshake, PC associated with it). Record latency `t1-t0`, count completed recovery intervals. If reset/stop/trap/other redirect supersedes recovery, mark censored rather than invent latency. Sum durations for completed intervals and separately count union of recovery-active cycles; clip/censor intervals crossing ROI. Report average only over completed intervals. This is observed recovery latency, not exact causal lost cycles, because memory/EXU stalls overlap. OFF ordinary taken redirect latency should use same measurement; keep it separate from misprediction latency. If implementing this is blocked, emit null and explicitly flag incomplete P1 requirement; do not infer from constant penalty.

### 4.4 Trace and oracle

Stock `TRACE=1` (`scr1_tracelog.sv`) is useful for diagnostic waveform/log. The trace PC and instruction can originate from different pipeline stages, and rows are not necessarily retirement events. Never treat row count as instret. Add compact simulation-only retirement event log when `--trace-events` enabled: cycle, pc, opcode/decoded class, actual_taken, actual_next_pc, offset, predicted_valid/taken/next_pc, writeback/signature data (as needed). Fetch instruction bytes from immutable ELF by PC for benchmark oracle if hardware lacks reliable retirement opcode; handle compressed lengths and exclude self-modifying code/debug. Validate event count against minstret for unmodified workloads. Use independent Python decode from raw instruction bytes, not a translation of RTL output flags. Compare PC sequence, register writes and architectural memory writes/signature between modes; time-dependent CSR reads may legitimately differ outside ROI, document exceptions and use deterministic directed tests. For baseline profile compute ANT, AT, BTFNT direction and next-PC predictions for eligible conditional branches. Compare actual mode's outcomes with oracle on same eligible stream. No fake baseline physical mispredictions: virtual ANT direction MPKI is a theoretical reference, not measured recovery.

## 5. Raw data contract

One JSON object per workload/mode/config/seed/ROI; output atomically to unique path. JSON keys (schema version 1):

```json
{
  "schema_version": 1,
  "run_id": "example",
  "mode": "OFF",
  "workload": "coremark",
  "config": "MAX",
  "bus": "AHB",
  "imem_pattern": "FFFFFFFF",
  "dmem_pattern": "FFFFFFFF",
  "seed": null,
  "roi_id": "hot_region_v1",
  "binary_sha256": "<actual SHA256>",
  "status": "PASS",
  "benchmark_valid": true,
  "iterations": null,
  "cycles": null,
  "instret": null,
  "mcycle_delta": null,
  "minstret_delta": null,
  "conditional": {
    "total": null, "taken": null, "backward": null,
    "backward_taken": null, "forward_nonnegative": null,
    "forward_taken": null, "eligible": null,
    "predictions": null, "direction_errors": null,
    "next_pc_errors": null
  },
  "direct_jump": {"total": null, "eligible": null, "predictions": null, "next_pc_errors": null},
  "indirect_jump": {"total": null},
  "redirects": {"early": null, "late_conditional_recovery": null, "late_direct_recovery": null,
    "ordinary_conditional": null, "ordinary_direct": null, "ordinary_indirect": null, "system": null},
  "recovery": {"completed": null, "censored": null, "latency_sum": null, "active_union_cycles": null},
  "imem_requests": null,
  "discarded_responses": null,
  "ifu_starvation_cycles": null,
  "exu_stall_cycles": null
}
```

Example is schema illustration, not valid measured result; null indicates unavailable, not zero. On PASS measured mandatory fields must be populated; OFF actual predictions/errors = 0, actual accuracy undefined. Add oracle section with eligible counts and errors per virtual mode; keep it distinct from hardware counters. Store toolchain manifest reference and raw logs. Define P0: functional statuses, correctness signatures, cycles, instret, conditional counts/actual predictions/direction/next-PC errors, direct counts/predictions/next-PC errors and oracle. P1: recovery, redirect breakdown, memory transactions/stalls, benchmark normalized scores; P1 must be implemented for full report or marked explicitly incomplete. P2: optional physical synthesis/power. Fmax and area become required if claiming physical speedup.

### Validation

- PASS requires process exit success, all expected tests present and passing, testbench PASS and benchmark-specific validation. CoreMark check CRC/validation output (not only a0 exit); classify official timing compliance separately. Dhrystone check expected final values and iteration count, not just printed speed.
- Check nonnegative integers, cycles > 0, instret > 0 for measured workloads; branch/jump totals <= instret; class totals mutually exclusive; backward+forward_nonnegative=conditional total; taken=backward_taken+forward_taken; each subset within parent.
- `0 <= errors <= predictions <= eligible <= total`, direct errors within direct predictions. Correct count = predictions − errors. Do not require direction errors equal next-PC errors (target=fallthrough).
- For OFF no hardware predictions; AT/BTFNT full eligible coverage; BTFNT_JAL conditional and direct eligible coverage. AT/BTFNT direct predictions zero. No prediction for indirect jumps.
- Counters agree with independent trace on controlled test; identical deterministic inputs imply same hot-region retired instructions and branches. Reject or flag mismatched paired runs for investigation, not automatic speedup.
- `test_results.txt` expected-set check: report skipped tests separately; applicable tests selected identically in all modes. Missing tests or extra unexpected results must be surfaced.

## 6. Workloads and experiment matrix

| Suite | Modes | Workloads | Conditions |
|---|---|---|---|
| baseline | pristine, OFF | stock functional, CoreMark/Dhrystone, micro | MAX/AHB, no delay |
| smoke | all four | hello, directed short tests | no delay |
| full | all four | all applicable ISA/arch/compliance/isr, CoreMark/Dhrystone, all micro | MAX/AHB, no delay |
| memory | all four | CoreMark/Dhrystone, representative micro | IMEM max/random separately from DMEM |
| config (optional) | all supported | full | BASE/MIN, AXI, separately |

Upstream Makefile defines `FFFFFFFF` no delay, `00000001` maximum delay, `00000000` random delay. Verify actual model and seed handling in pinned TB. Do not assume pattern equals literal number of cycles. Memory suite: (no,no), (max,no), (no,max), (random,no), (no,random), optionally (random,random). Implement explicit reproducible seed injection in actual random delay generator, record it; use fixed list 1..20 for random cases, identical across modes. Same seed does not guarantee same per-request latency when speculative request streams differ; document limitation and optionally use deterministic address-indexed latency schedule to test sensitivity. Deterministic runs repeat twice, require exact counters, then keep one result (not two independent samples). Random runs report paired speedup by seed, median, spread and paired bootstrap 95% CI (e.g. 10,000 resamples with fixed analysis seed); do not fabricate statistical uncertainty for deterministic runs.

Microbenchmarks implement with existing SCR1 startup/linker/termination conventions and add target to actual test build flow. Include no branches; backward/forward taken/not taken; loop N; alternating; fixed LFSR sequence; nested loops; RVC branches; direct jumps; indirect jumps; split instruction; wrong-path side effects and IRQ/fault cases. Functional edge cases not necessarily performance benchmarks. Count target PC separately when loop/control code contains additional branches. Verify expected instruction encodings in dump, fixed iteration counts, signatures, exact oracle numbers. For no-branch test use unrolled fixed straight-line region. Use `.option norvc` where needed, explicit compressed mnemonics for RVC. Watchdog all runs.

## 7. Runner algorithm

1. Load and validate config, verify dependencies, generate expected run IDs and manifest; freeze software artifacts by ISA/config. Run pristine baseline first when requested.
2. For each configuration/mode compile RTL once (or rebuild when required); functional runs gate performance. Use subprocess list args, check exit code, timeout and log stderr/stdout. Archive build options and artifacts; avoid shell injection.
3. Run each workload in isolation or implement unique per-test output naming in testbench. Stock trace file can be overwritten/appended across tests; preserve it per invocation. Resolve test results from actual build location, not first arbitrary file returned by glob.
4. Check functional and benchmark status, parse raw JSON, validate schema and hashes, save failures; only valid matched runs enter metrics. Save oracle agreement and baseline checks.
5. Calculate metrics, comparisons, figures and report; produce explicit completeness status. Report files generated even for partial failures, but return nonzero. Resume only if every provenance field matches; otherwise new run ID.

## 8. Derived metrics (Python)

For same workload/ROI/binary/config/seed, baseline values C0, I0; modified C, I; B conditional count, P conditional predictions, Md direction errors, Mn next-PC errors, J direct count, PJ direct predictions, MJ direct next-PC errors. Use floating point, no early rounding.

| Metric | Formula | Interpretation |
|---|---|---|
| CPI | C/I | lower is better |
| IPC | I/C | higher, inverse CPI |
| Speedup | C0/C | >1 improvement |
| Cycle reduction % | 100(1−C/C0) | positive improvement |
| Performance increase % | 100(C0/C−1) | distinct from cycle reduction |
| Conditional frequency % | 100 B/I | workload characteristic |
| Conditional direction accuracy % | 100(1−Md/P) | N/A if P=0 |
| Conditional next-PC accuracy % | 100(1−Mn/P) | N/A if P=0 |
| Direction MPKI | 1000 Md/I | OFF actual N/A for comparison |
| Next-PC MPKI | 1000 Mn/I | actual prediction errors |
| Coverage % | 100 P/B | N/A if B=0 |
| Eligible coverage % | 100 P/eligible | N/A if eligible=0 |
| Direct next-PC accuracy % | 100(1−MJ/PJ) | N/A if PJ=0 |
| Direct coverage % | 100 PJ/J | N/A if J=0 |
| Mean observed recovery latency | latency_sum/completed | exclude censored |
| Recovery occupancy % | 100 active_union_cycles/C | not causal CPI decomposition |
| IMEM requests per 1000 inst | 1000 requests/I | memory pressure |
| CoreMark/MHz (internal) | iterations*1e6/C | only benchmark ROI |
| DMIPS/MHz (internal) | iterations*1e6/(1757*C) | only benchmark ROI |
| Incremental JAL speedup | C_BTFNT/C_BTFNT_JAL | isolated extension effect |

For OFF plot virtual ANT accuracy/MPKI as explicitly labelled theoretical baseline, not actual BPU events. Do not label zero actual errors OFF as perfect accuracy. Report conditional and direct separately and use identical eligible denominator for oracle comparisons. If P=0 show N/A. Normalize benchmark scores by measured cycles only if ROI covers corresponding timed iterations. CoreMark short simulation may not meet official run-duration criteria; mark internal comparative score, not certified result. For aggregated speedup across heterogeneous workloads use geometric mean of per-workload paired ratios (equal weight), never arithmetic mean of CPI without rationale; keep microbenchmarks separate from standard benchmarks. Do not average raw cycles across unlike tasks. Report each workload individually.

## 9. Required graphs

Use matplotlib noninteractive Agg; generate SVG (vector for diploma) and PNG 200–300 dpi. Stable order OFF, AT, BTFNT, BTFNT_JAL and consistent distinguishable labels/colors; no fake data, no interpolation across categorical delay patterns. Bars start at zero for absolute metrics; speedup has reference line 1; cycle reduction reference 0. Show units, workload, config, conditions and legend. Missing values labelled N/A, not plotted as zero. For random runs show median and uncertainty interval clearly labelled. Provide underlying CSV for each figure. Russian labels or consistent English labels; choose one convention for all.

| File basename | Plot | Data |
|---|---|---|
| 01_cycles | grouped bars | actual cycles by workload/mode |
| 02_cpi | grouped bars | CPI |
| 03_speedup | grouped bars | paired baseline speedup, line 1 |
| 04_cycle_reduction | grouped bars | percent cycles saved |
| 05_conditional_accuracy | grouped bars | actual conditional direction accuracy; OFF virtual ANT distinguished |
| 06_conditional_mpki | grouped bars | direction MPKI, virtual OFF clearly distinguished |
| 07_next_pc_mpki | grouped bars | actual conditional next-PC MPKI, OFF N/A |
| 08_coverage | grouped bars | conditional and direct coverage separately |
| 09_direct_jump | grouped bars | direct accuracy and late direct redirects (separate figures) |
| 10_redirects | grouped bars | early vs late vs ordinary per class; normalize per 1000 inst |
| 11_recovery | grouped bars | latency and occupancy separately; show censored counts |
| 12_imem | grouped bars | requests/discards per 1000 inst |
| 13_benchmark_scores | bars | CoreMark/MHz and DMIPS/MHz separate axes/files |
| 14_memory_sensitivity | grouped bars | speedup per memory pattern, paired CI for random |
| 15_jal_incremental | bars | BTFNT_JAL vs BTFNT speedup |
| 16_branch_profile | stacked bars | backward/forward × taken/not taken (baseline) |
| 17_stalls | grouped bars | IFU starvation and EXU stall % (not stacked unless disjoint) |

For readability split standard benchmarks and microbenchmarks into separate figures when necessary. Include table of PASS/FAIL and instret checks in report (not a misleading performance graph). Graph all mandatory metrics, provide optional IPC in CSV/figure; CPI already conveys inverse relation.

Plot implementation outline:

```python
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

# validated metrics indexed by workload/mode; missing -> NaN
# separate config/memory group; do not average different workloads
fig, ax = plt.subplots(figsize=(9, 5), layout='constrained')
# ax.bar(...) for each mode, stable positions
ax.set_ylabel('Speedup (×)')
ax.axhline(1, linestyle='--', color='gray')
# annotate values and missing data, add legend, save both formats
fig.savefig(out / '03_speedup.svg')
fig.savefig(out / '03_speedup.png', dpi=250)
plt.close(fig)
```

This is an outline; implement reusable plot helper, tests for data alignment, and actual grouping. Never generate final reports from fixture/example data.

## 10. Synthesis extension

If target FPGA/ASIC flow is available, compile all four modes using same device/library, constraints, tools and optimization/implementation seeds. Exclude simulation monitors. Save timing reports, resource counts (LUT/FF separately, or area in same units), critical path, slack, achieved Fmax method. If clock gating/constraints differ, document. Measure fixed-frequency speedup and estimated maximum-frequency speedup `C0/C * f/f0`; state estimate not board measurement. Additional figures: Fmax, relative area, frequency-adjusted speedup, performance/area (same area metric, not LUT+FF sum). If not performed, state only cycle-level RTL conclusions, no claim of improved physical throughput or area. Power requires validated switching activity and technology model; optional.

## 11. Test cases for automation itself

| ID | Input | Expected |
|---|---|---|
| T01 | C0=1000,C=800,I=500 | CPI=1.6, speedup=1.25, reduction=20% |
| T02 | B=100,P=100,Md=20,I=1000 | accuracy=80%, MPKI=20 |
| T03 | zero predictions / zero branches | N/A, no division by zero |
| T04 | backward=40, backward_taken=35, forward=60, forward_taken=15 | AT errors=50, ANT=50, BTFNT=20 |
| T05 | malformed/missing JSON, negative counter, P>B | reject, nonzero exit |
| T06 | benchmark CRC fail despite TB PASS | reject performance row |
| T07 | mismatched binary/ROI/config/seed | reject pairing |
| T08 | build/test timeout and stale artifacts | archive failure; never use stale result |
| T09 | deterministic repeat differs | fail consistency check |
| T10 | target=fallthrough | direction and next-PC errors independent |
| T11 | missing mode or unsupported synthesis | explicit incomplete/N/A, no fake bar |
| T12 | random seed pair missing | flag incomplete; do not pair unrelated seeds |
| T13 | ROI known assembly sequence | exact bounds and retirement counts |
| T14 | output graphics | SVG/PNG nonempty, CSV values match plotted series |

Implement pytest for parser/oracle/formulas and fake subprocess integration for orchestration; then real smoke test with Verilator. Fixtures must be separated from real experiment results. Verify oracle immediate decoding on signed boundary vectors, compressed opcodes, wrap and illegal encodings.

## 12. Acceptance and final report

- One command runs complete comparison of all three BPU policies and OFF; pristine baseline retained and compared.
- All applicable functional tests pass, benchmark validity checked, directed wrong-path tests and oracle agreement pass. No missing or mixed binaries. Failures clearly reported.
- Raw logs, manifests, per-run JSON, CSV, SVG/PNG, and report.md saved outside temporary build; rerun deterministic experiment reproduces metrics.
- Report includes configuration, SHA, tool versions, boundaries, exact formulas, seed policy, limitations, tables per workload, graphs, and discussion of accuracy vs actual speedup. Evaluate BTFNT vs AT and BTFNT_JAL vs BTFNT separately; explain regressions using measured events, not assumptions.
- No fixed minimum speedup is required for correctness. Scientific conclusion may be negative. If using engineering goals (e.g. 5% faster), agree before final measurements and report them separately.

## 13. Sources and implementation limitations

- https://github.com/syntacore/scr1/blob/master/README.md
- https://github.com/syntacore/scr1/blob/master/Makefile
- https://github.com/syntacore/scr1/tree/master/src/core/pipeline
- https://github.com/syntacore/scr1/tree/master/src/tb
- https://github.com/syntacore/scr1/tree/master/sim/tests/benchmarks
- https://github.com/eembc/coremark

The file specifies implementation, not an already working test framework. Actual hierarchy, simulator options, ROI hooks, random seed injection and exact event qualifiers need local verification against pinned revision. The author of this plan did not run RTL or synthesize the core. MAX/AHB and Python tooling are chosen initial defaults; additional configurations require explicit verification.
