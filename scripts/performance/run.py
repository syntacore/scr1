"""Compare SCR1 static branch predictors using the repository Makefiles."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile
import time
import tomllib

from . import oracle
from .metrics import compare
from .parse import parse_log, validate_benchmark

ROOT = Path(__file__).resolve().parents[2]
CONFIG = tomllib.loads(Path(__file__).with_name("config.toml").read_text())
NO_DELAY = "FFFFFFFF"
MAX_DELAY = "00000001"
RANDOM = "00000000"
PREFIX = os.environ.get("CROSS_PREFIX", "riscv64-unknown-elf-")


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def save(path, data):
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
    tmp.replace(path)


def capture(*args):
    return subprocess.check_output(args, cwd=ROOT, text=True).strip()


def command(args, log, timeout, cwd=ROOT):
    with log.open("w") as f:
        f.write("$ " + repr(list(map(str, args))) + "\n")
        f.flush()
        subprocess.run(args, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, check=True, timeout=timeout)


def unique(paths):
    paths = list(paths)
    if len(paths) != 1:
        raise ValueError(f"Expected one build artifact, found {paths}")
    return paths[0]


def source_manifest():
    sources = [ROOT / "Makefile", ROOT / "sim/Makefile"]
    for folder in ("src", "sim/tests", "sim/verilator_wrap", "scripts/performance"):
        sources += [p for p in (ROOT/folder).rglob("*") if p.is_file()
                    and "__pycache__" not in p.parts and ".pytest_cache" not in p.parts]
    return {str(p.relative_to(ROOT)): digest(p) for p in sorted(sources)}


def software(targets, work, logs, args):
    images = {}
    for target in targets:
        folder = work / target
        command(["make", "tests", f"BUILD_ROOT={folder}", f"TARGETS={target}", "CFG=MAX",
                 "BUS=AHB", "BPU=OFF", "PERF_MONITOR=1", "TRACE=0",
                 f"ITERATIONS={CONFIG['coremark_iterations']}"], logs/f"sw-{target}.log", args.timeout)
        info = unique(folder.glob("tests_*/test_info"))
        names = info.read_text().split()
        if not names or set(names) & images.keys() or len(set(names)) != len(names):
            raise ValueError(f"Empty or duplicate test set in {info}")
        for name in names:
            image = info.parent/name
            elf = image.with_suffix(".elf")
            images[name] = dict(hex=digest(image), elf=digest(elf), target=target, file=image)
    return images


def simulator(mode, work, logs, args):
    bld = work/mode
    bld.mkdir()
    if mode == "pristine":
        original = bld/"original"
        # Only the testbench instrumentation comes from the working tree.
        archive = bld/"src.tar"
        subprocess.run(["git", "archive", "-o", archive, CONFIG["pristine"], "src"], cwd=ROOT, check=True)
        with tarfile.open(archive) as tar:
            tar.extractall(original, filter="data")
        shutil.copytree(ROOT/"src/tb", original/"src/tb", dirs_exist_ok=True)
        cmd = ["make", "-C", ROOT/"sim", f"-j{args.jobs}", "build_verilator", f"root_dir={ROOT}",
               f"bld_dir={bld}", f"rtl_src_dir={original}/src/", f"rtl_inc_dir={original}/src/includes",
               f"rtl_inc_tb_dir={original}/src/tb", "BUS=AHB", "SIM_CFG_DEF=SCR1_CFG_RV32IMC_MAX",
               "SIM_TRACE_DEF=SCR1_TRACE_LOG_DIS", "PERF_DEF=+define+SCR1_PERF_MONITOR", "BPU_DEF=",
               "SIM_BUILD_OPTS=--assert"]
    else:
        cmd = ["make", f"-j{args.jobs}", "build_verilator", f"BUILD_ROOT={bld}", f"BPU={mode}",
               "BUS=AHB", "CFG=MAX", "PERF_MONITOR=1", "TRACE=0", "SIM_BUILD_OPTS=--assert"]
    command(cmd, logs/f"rtl-{mode}.log", args.timeout)
    return unique(bld.glob("**/verilator/Vscr1_top_tb_ahb"))


def run_tb(sim, images, names, run, args, mode, patterns, seed, markers=None):
    run.mkdir(parents=True)
    for name in names:
        item = images[name]
        for file in (item["file"], item["file"].with_suffix(".elf")):
            if digest(file) != item[file.suffix[1:]]:
                raise ValueError(f"Frozen image changed: {file}")
            (run/file.name).symlink_to(file)
        adapter = item["file"].parent/item["target"]
        if (adapter/"ref_data").is_dir() and not (run/adapter.name).exists():
            (run/adapter.name).symlink_to(adapter, target_is_directory=True)
    (run/"test_info").write_text("".join(name+"\n" for name in names))
    cmd = [sim, "+test_info=test_info", "+test_results=test_results.txt", f"+imem_pattern={patterns[0]}",
           f"+dmem_pattern={patterns[1]}", f"+verilator+seed+{seed or 1}"]
    if args.suite == "memory":
        cmd.append(f"+timeout_cycles={CONFIG['memory_timeout_cycles']}")
    if markers:
        cmd.extend([f"+roi_start={markers[0]}", f"+roi_stop={markers[1]}", "+trace_events=events.txt"])
    command(cmd, run/"sim.log", args.timeout, run)
    log = (run/"sim.log").read_text()
    stats = parse_log(log, (run/"test_results.txt").read_text(), names, mode)
    return log, stats


def symbols(elf):
    return {parts[2]: parts[0] for line in capture(PREFIX+"nm", str(elf)).splitlines()
            if len(parts := line.split()) == 3}


def raw_row(name, mode, item, region, row, errors, trace_hash, patterns, seed):
    b, t = row["conditional"], row["taken"]
    cond = dict(total=b, eligible=row["eligible"], eligible_taken=row["eligible_taken"], taken=t, forward_nonnegative=b-row["backward"],
                forward_taken=t-row["backward_taken"])
    for k in ("predictions", "direction_errors", "next_pc_errors", "backward", "backward_taken"):
        cond[k] = row[k]
    result = dict(schema_version=1, mode=mode, workload=name, status="PASS", config="MAX", bus="AHB",
                  benchmark_valid=True, roi_id=region, binary_sha256=item["hex"], elf_sha256=item["elf"],
                  commit_trace_sha256=trace_hash, conditional=cond, oracle=errors, seed=seed,
                  imem_pattern=patterns[0], dmem_pattern=patterns[1],
                  iterations={"coremark": 1, "dhrystone21": 500}.get(name),
                  direct_jump=dict(total=row["direct"], eligible=row["direct_eligible"],
                                   predictions=row["direct_predictions"], next_pc_errors=row["direct_errors"]),
                  indirect_jump=dict(total=row["indirect"]),
                  redirects=dict(early=row["early"], late_conditional_recovery=row["recovery"],
                                 late_direct_recovery=row["direct_recoveries"], ordinary_conditional=row["ordinary_branch"],
                                 ordinary_direct=row["ordinary_direct"], ordinary_indirect=row["ordinary_indirect"],
                                 system=row["system"]),
                  recovery={k: row[k] for k in ("completed", "censored", "latency_sum", "active_union_cycles", "predicted_recovery_cycles")})
    for k in ("cycles", "instret", "mcycle_delta", "minstret_delta", "cycle_start", "instret_start",
              "cycle_stop", "instret_stop", "imem_requests", "discarded_responses", "ifu_starvation_cycles",
              "exu_stall_cycles", "backpressure", "commit_hash", "timing_hash"):
        result[k] = row[k]
    return result


def pack(src, dest):
    with src.open("rb") as f, gzip.open(dest, "wb", compresslevel=5) as outf:
        shutil.copyfileobj(f, outf)


def measured(sim, images, name, region, patterns, seed, mode, out, work, args):
    workload = name if region == "scr1_roi" else region
    key = f"{patterns[0]}-{patterns[1]}-{seed or 'fixed'}"
    dest = out/"raw"/mode/"MAX"/workload/key
    dest.mkdir(parents=True, exist_ok=True)
    item = images[name+".hex"]
    elf = item["file"].with_suffix(".elf")
    addresses = symbols(elf)
    bounds = [addresses[f"{region}_{end}"] for end in ("start", "stop")]
    checkpoint = dest/"checkpoint.json"
    if args.resume and checkpoint.exists():
        hashes = json.loads(checkpoint.read_text())
        if all((dest/k).is_file() and digest(dest/k)==v for k,v in hashes.items()):
            result = json.loads((dest/"result.json").read_text())
            if (result["elf_sha256"], result["binary_sha256"]) == (item["elf"], item["hex"]):
                return result
    prev = None
    for attempt in range(1 if seed else 2):
        run = work/"runs"/mode/workload/key/str(attempt)
        try:
            log, stats = run_tb(sim, images, [name+".hex"], run, args, mode, patterns, seed, bounds)
        except Exception as exc:
            for filename in ("sim.log", "test_results.txt"):
                if (run/filename).is_file():
                    shutil.copyfile(run/filename, dest/f"failed-{attempt}-{filename}")
            save(dest/"failure.json", dict(status="FAIL", reason=str(exc), work=str(run)))
            raise
        shutil.copyfile(run/"sim.log", dest/f"sim-{attempt}.log")
        row = stats[name+".hex"]
        validate_benchmark(name, log)
        if row["instret"] != row["minstret_delta"] or row["cycles"] != row["mcycle_delta"]:
            raise ValueError(f"{name} CSR cross-check failed")
        if region == "straight" and (row["conditional"] != 0 or row["instret"] != 12):
            raise ValueError("Straight-line marker boundaries are incorrect")
        if region == "jumps" and (row["direct"], row["indirect"]) != (4, 4):
            raise ValueError("Nested call test must retire four direct and four indirect jumps")
        if attempt:
            if row != prev or digest(run/"events.txt") != first_trace:
                raise ValueError(f"{workload}: deterministic repeat mismatch")
        else:
            expected_sites = CONFIG["sites"].get(region, {}) if name == "branch_prediction" else {}
            sites = {int(addresses[label], 16): dict(label=label, retired=0, taken=0, btfnt_errors=0)
                     for label in expected_sites}
            errors, arch_hash = oracle.verify_trace(run/"events.txt", elf, mode, row, sites)
            result = raw_row(workload, mode, item, region, row, errors, arch_hash, patterns, seed)
            for pc, site in sites.items():
                if [site[k] for k in ("retired", "taken", "btfnt_errors")] != expected_sites[site["label"]]:
                    raise ValueError(f"Unexpected branch profile for {site['label']} at {pc:#x}: {site}")
            if sites:
                result["branch_sites"] = {f"{pc:08x}": site for pc, site in sites.items()}
            result.update(run_id=out.name, markers=bounds, repeat_count=1 if seed else 2)
            if args.trace_events or name == "branch_prediction":
                pack(run/"events.txt", dest/"events.txt.gz")
            first_trace = digest(run/"events.txt")
            prev = row
        (run/"events.txt").unlink()
    save(dest/"result.json", result)
    save(checkpoint, {f.name:digest(f) for f in dest.iterdir() if f.is_file() and f != checkpoint})
    return result


def matrix(suite, seed_option):
    cases = [((NO_DELAY, NO_DELAY), None)]
    if suite == "memory":
        cases.extend([((MAX_DELAY, NO_DELAY), None), ((NO_DELAY, MAX_DELAY), None)])
        for seed in seed_option or range(1, 21):
            cases.extend([((RANDOM, NO_DELAY), seed), ((NO_DELAY, RANDOM), seed)])
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--suite", choices=["baseline", "smoke", "full", "memory"], default="smoke")
    policies = ["pristine", "OFF", "AT", "BTFNT", "BTFNT_JAL"]
    parser.add_argument("--modes", nargs="+", choices=policies)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--seed", type=int, nargs="+")
    parser.add_argument("--timeout", type=int, default=CONFIG["timeout"])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--dry-run", action="store_true")
    parser.add_argument("--resume", action="store_true")
    parser.add_argument("--trace-events", action="store_true")
    args = parser.parse_args()
    modes = args.modes or (policies[:2] if args.suite == "baseline" else policies[1:])
    if "OFF" not in modes or len(set(modes)) != len(modes):
        parser.error("Choose unique modes including OFF for paired comparisons")
    if min(args.timeout, args.jobs, *(args.seed or [1])) < 1:
        parser.error("Timeout, jobs and seeds must be positive")
    if args.seed and (args.suite != "memory" or len(set(args.seed)) != len(args.seed)):
        parser.error("Supply unique seeds for the memory suite")
    modes = sorted(modes, key=policies.index)
    targets = CONFIG["targets"] if args.suite in ("baseline", "full") else ["hello", "branch_prediction"]
    if args.suite == "memory":
        targets += ["coremark", "dhrystone21"]
    cases = matrix(args.suite, args.seed)
    if args.dry_run:
        print(json.dumps(dict(modes=modes, targets=targets, memory=cases), indent=2))
        return 0
    out = (args.output or ROOT/"results/bpu"/time.strftime("%Y%m%d-%H%M%S")).resolve()
    out.mkdir(parents=True, exist_ok=True)
    provenance = dict(suite=args.suite, modes=modes, cases=cases, targets=targets, config=CONFIG,
                      git=capture("git", "rev-parse", "HEAD"), submodules=capture("git", "submodule", "status", "--recursive"),
                      files=source_manifest(), gcc=capture(PREFIX+"gcc", "--version"),
                      verilator=capture("verilator", "--version"), trace_events=args.trace_events)
    # Normalize tuples to their JSON representation before comparing a saved run.
    provenance = json.loads(json.dumps(provenance))
    resumed = args.resume and (out/"manifest.json").exists()
    if resumed:
        old = json.loads((out/"manifest.json").read_text())
        if old["provenance"] != provenance:
            parser.error("Cannot resume a different source, toolchain or matrix")
        if old["status"] == "PASS" and all((out/p).is_file() and digest(out/p) == h for p,h in old["artifacts"].items()):
            print(out/"report.md")
            return 0
        # Rebuild in fresh directories. Reuse an ROI only if its checkpoint
        # and frozen software hashes still match this exact manifest.
    elif any(out.iterdir()):
        parser.error("Output must be empty or explicitly resumed")
    if any(line.startswith(("-", "+", "U")) for line in subprocess.check_output(
            ["git", "submodule", "status", "--recursive"], cwd=ROOT, text=True).splitlines()):
        parser.error("Initialize pinned submodules before running")
    logs = out/"logs"
    logs.mkdir(exist_ok=True)
    (ROOT/"build").mkdir(exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="bpu-", dir=ROOT/"build"))
    manifest = dict(provenance=provenance, work=str(work), status="RUNNING")
    save(out/"manifest.json", manifest)
    try:
        images = software(targets, work, logs, args)
        manifest["images"] = {name:{k:v for k,v in item.items() if k != "file"} for name,item in images.items()}
        with tarfile.open(out/"inputs.tar.gz", "w:gz") as archive:
            references = set()
            for item in images.values():
                for path in (item["file"], item["file"].with_suffix(".elf")):
                    archive.add(path, arcname=path.name)
                ref = item["file"].parent/item["target"]/"ref_data"
                if ref.is_dir() and ref not in references:
                    archive.add(ref, arcname=f"{item['target']}/ref_data")
                    references.add(ref)
        names = sorted(images)
        functionality, measured_rows = {}, []
        benchmarks = [(k, "scr1_roi") for k in ("branch_prediction", "coremark", "dhrystone21") if k in targets]
        if args.suite != "memory":
            benchmarks += [("branch_prediction", r) for r in CONFIG["micro_regions"]]
        for mode in modes:
            sim = simulator(mode, work, logs, args)
            run = work/"functional"/mode
            _, stats = run_tb(sim, images, names, run, args, mode, (NO_DELAY, NO_DELAY), None)
            dest = out/"raw"/mode/"MAX"/"functional"
            dest.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(run/"test_results.txt", dest/"test_results.txt")
            pack(run/"sim.log", dest/"sim.log.gz")
            save(dest/"counters.json", stats)
            functionality[mode] = stats
            if mode == "OFF" and "pristine" in functionality and stats != functionality["pristine"]:
                raise ValueError("Pristine and OFF differ in functional counters or retirement timing")
            if mode in ("AT", "BTFNT", "BTFNT_JAL"):
                for n, s in stats.items():
                    if s.get("signature_hash") != functionality["OFF"][n].get("signature_hash"):
                        raise ValueError(f"Memory signature mismatch for {n}")
                    # Timed benchmarks print clock-dependent values outside their ROI.
                    if n not in ("coremark.hex", "dhrystone21.hex") and s["commit_hash"] != functionality["OFF"][n]["commit_hash"]:
                        raise ValueError(f"Retirement mismatch for {n}")
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                tasks = [pool.submit(measured, sim, images, name, region, pat, seed, mode, out, work, args)
                         for pat, seed in cases for name, region in benchmarks]
                measured_rows.extend(f.result() for f in tasks)
        base = {(r["workload"],r["seed"],r["imem_pattern"],r["dmem_pattern"]):r for r in measured_rows if r["mode"] == "OFF"}
        for row in measured_rows:
            ref = base[row["workload"],row["seed"],row["imem_pattern"],row["dmem_pattern"]]
            compare(ref, row)
            if row["mode"] in ("AT", "BTFNT", "BTFNT_JAL"):
                for key, expected in ref["oracle"][oracle.conditional_policy(row["mode"])].items():
                    if row["conditional"][key] != expected:
                        raise ValueError(f"{row['mode']} {key} differs from OFF oracle for {row['workload']}")
            if row["mode"] == "pristine" and any(ref[k] != row[k] for k in (
                    "cycles", "timing_hash", "conditional", "recovery", "redirects", "imem_requests", "discarded_responses")):
                raise ValueError("Pristine timing differs from OFF")
        from .plots import render
        render(out, len(names))
        for log in logs.glob("*.log"):
            pack(log, log.with_suffix(".log.gz"))
            log.unlink()
        manifest["status"] = "PASS"
        manifest["artifacts"] = {str(f.relative_to(out)):digest(f) for f in out.rglob("*")
                                 if f.is_file() and f.name != "manifest.json"}
    except Exception as exc:
        manifest.update(status="FAIL", reason=str(exc))
        (out/"report.md").write_text(f"# Incomplete BPU experiment\n\n{exc}\n\nBuild and run logs: {work}\n")
        raise
    finally:
        save(out/"manifest.json", manifest)
    print(out/"report.md")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
