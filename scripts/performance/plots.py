"""Generate figures and their source CSVs from paired, validated measurements."""
import argparse
import csv
import json
from pathlib import Path
from statistics import median
import random

import matplotlib
matplotlib.use("Agg")
matplotlib.rcParams["svg.hashsalt"] = "scr1-bpu-v1"
import matplotlib.pyplot as plt
from .metrics import compare, metrics, ratio
from .report import write


def table(path, rows):
    with path.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=rows[0].keys())
        writer.writeheader()
        writer.writerows(rows)


def chart(folder, name, rows, columns, reference=None):
    colors = {"OFF": "#456583", "AT": "#d17433", "BTFNT": "#26816b", "BTFNT_JAL": "#8456a3"}
    modes = [mode for mode in colors if any(r["mode"] == mode for r in rows)]
    width = 0.8 / len(modes)
    names = sorted({r["workload"] for r in rows})
    lookup = {(r["workload"],r["mode"]):r for r in rows}
    fig, axes = plt.subplots(len(columns), 1, figsize=(8, 2.8*len(columns)+0.8), squeeze=False, layout="constrained")
    csv_rows = []
    for ax, (field, label) in zip(axes[:,0], columns.items()):
        for m, mode in enumerate(modes):
            xs, ys = [], []
            for i, workload in enumerate(names):
                value = lookup[workload,mode][field]
                csv_rows.append(dict(workload=workload, mode=mode, metric=field, value=value))
                x = i+(m-(len(modes)-1)/2)*width
                if value is None:
                    ax.text(x, 0.02, "N/A", transform=ax.get_xaxis_transform(), ha="center", fontsize=7)
                else:
                    xs.append(x)
                    ys.append(value)
            ax.bar(xs, ys, width=width*0.95, label=mode, color=colors[mode])
        if reference is not None:
            ax.axhline(reference, color="gray", lw=1, ls="--")
        ax.set_ylabel(label)
        ax.set_xticks(range(len(names)), names, rotation=15, ha="right")
        ax.grid(axis="y", alpha=0.18)
    axes[0,0].legend()
    fig.suptitle("SCR1 MAX/AHB · no added memory delay")
    for ext in ("svg","png"):
        fig.savefig(folder/f"{name}.{ext}", dpi=210, metadata={"Date":None} if ext == "svg" else None)
    plt.close(fig)
    table(folder/f"{name}.csv", csv_rows)


def memory_plot(folder, rows):
    groups = {}
    for row in rows:
        if row["mode"] in ("AT", "BTFNT", "BTFNT_JAL"):
            groups.setdefault((row["mode"],row["workload"],row["imem_pattern"],row["dmem_pattern"]), []).append(row)
    if not groups:
        return
    summary = []
    rng = random.Random(5741)
    for (mode, name, imem, dmem), group in sorted(groups.items()):
        vals = [r["speedup"] for r in group]
        lo = hi = None
        if group[0]["seed"] is not None and len(vals) >= 2:
            samples = sorted(median(rng.choices(vals,k=len(vals))) for _ in range(10000))
            lo, hi = samples[249], samples[9749]
        summary.append(dict(mode=mode, workload=name, imem=imem, dmem=dmem, n=len(vals), median=median(vals),
                            minimum=min(vals), maximum=max(vals), ci_low=lo, ci_high=hi))
    table(folder/"14_memory_sensitivity.csv", summary)
    patterns = sorted({(r["imem"],r["dmem"]) for r in summary})
    fig, ax = plt.subplots(figsize=(9,4.2), layout="constrained")
    series = sorted({(r["workload"], r["mode"]) for r in summary})
    for j, (name, mode) in enumerate(series):
        for r in (v for v in summary if (v["workload"], v["mode"]) == (name, mode)):
            i = patterns.index((r["imem"],r["dmem"]))
            y = r["median"]
            err = None if r["ci_low"] is None else [[y-r["ci_low"]],[r["ci_high"]-y]]
            ax.errorbar(i+(j-(len(series)-1)/2)*0.8/len(series), y, yerr=err, marker="o",
                        color=f"C{j}", label=f"{name} {mode}" if i == 0 else None, capsize=3)
    labels = {"FFFFFFFF":"normal", "00000001":"max", "00000000":"random"}
    ax.set_xticks(range(len(patterns)), [f"{labels[i]}/{labels[d]}" for i,d in patterns])
    ax.set(xlabel="IMEM / DMEM delay", ylabel="Speedup vs OFF (×)", title="MAX/AHB · median paired speedup and 95% bootstrap CI")
    ax.axhline(1,ls="--",color="gray")
    ax.legend()
    for ext in ("svg","png"):
        fig.savefig(folder/f"14_memory_sensitivity.{ext}", dpi=210, metadata={"Date":None} if ext == "svg" else None)
    plt.close(fig)


def render(out, tests):
    raw = [json.loads(p.read_text()) for p in sorted((out/"raw").rglob("result.json"))]
    if not raw or any(r["status"] != "PASS" for r in raw):
        raise ValueError("No complete performance data")
    keys = ("workload","imem_pattern","dmem_pattern","seed")
    bases = {tuple(r[k] for k in keys):r for r in raw if r["mode"] == "OFF"}
    btfnt = {tuple(r[k] for k in keys):r for r in raw if r["mode"] == "BTFNT"}
    rows, pairs = [], []
    for r in raw:
        key = tuple(r[k] for k in keys)
        base = bases[key]
        identity = {k:r[k] for k in ("workload","mode",*keys[1:])}
        paired = compare(base,r)
        paired["speedup_vs_btfnt"] = None
        if r["mode"] == "BTFNT_JAL" and key in btfnt:
            paired["speedup_vs_btfnt"] = compare(btfnt[key], r)["speedup"]
            if btfnt[key]["conditional"] != r["conditional"]:
                raise ValueError(f"{r['workload']} conditional profile differs from BTFNT")
        pairs.append(dict(**identity,**paired))
        row = dict(**identity,**metrics(r),**paired)
        b, d, i = r["conditional"], r["direct_jump"], r["instret"]
        row.update(direction_errors=b["direction_errors"], next_pc_errors=b["next_pc_errors"],
                   eligible_coverage=ratio(100*b["predictions"],b["eligible"]),
                   direct_coverage=ratio(100*d["predictions"],d["total"]),
                   direct_accuracy=ratio(100*(d["predictions"]-d["next_pc_errors"]),d["predictions"]),
                   direct_predictions=d["predictions"], direct_errors=d["next_pc_errors"],
                   predicted_recovery_cycles=r["recovery"].get("predicted_recovery_cycles"),
                   recovery_occupancy=100*r["recovery"]["active_union_cycles"]/r["cycles"],
                   recovery_censored=r["recovery"]["censored"],
                   requests_per_ki=1000*r["imem_requests"]/i, discards_per_ki=1000*r["discarded_responses"]/i,
                   starvation_pct=100*r["ifu_starvation_cycles"]/r["cycles"], exu_stall_pct=100*r["exu_stall_cycles"]/r["cycles"],
                   ant_accuracy=ratio(100*(b["total"]-r["oracle"]["ANT"]["direction_errors"]),b["total"]),
                   backward_taken=b["backward_taken"], backward_nt=b["backward"]-b["backward_taken"],
                   forward_taken=b["forward_taken"], forward_nt=b["forward_nonnegative"]-b["forward_taken"],
                   coremark_mhz=1e6/r["cycles"] if r["workload"]=="coremark" else None,
                   dmips_mhz=500e6/(1757*r["cycles"]) if r["workload"]=="dhrystone21" else None)
        row.update({f"{k}_per_ki":1000*v/i for k,v in r["redirects"].items()})
        rows.append(row)
    table(out/"metrics.csv",rows)
    table(out/"comparisons.csv",pairs)
    folder = out/"plots"
    folder.mkdir(exist_ok=True)
    data = [r for r in rows if r["mode"]!="pristine" and r["imem_pattern"]==r["dmem_pattern"]=="FFFFFFFF"]
    groups = [
        ("01_cycles", {"cycles":"Core clock cycles"}), ("02_cpi", {"cpi":"Cycles / retired instruction"}),
        ("03_speedup", {"speedup":"Speedup vs OFF (×)"}), ("04_cycle_reduction", {"cycle_reduction":"Cycles saved (%)"}),
        ("05_conditional_accuracy", {"direction_accuracy":"Direction accuracy (%)", "ant_accuracy":"Virtual ANT accuracy (%)"}),
        ("06_conditional_mpki", {"direction_mpki":"Direction errors / 1k inst.", "ant_direction_mpki":"Virtual ANT errors / 1k inst."}),
        ("07_next_pc_mpki", {"next_pc_mpki":"Wrong next PC / 1k inst."}),
        ("08_coverage", {"eligible_coverage":"Conditional coverage (%)", "direct_coverage":"Direct coverage (%)"}),
        ("09_direct_jump", {"direct_accuracy":"Direct next-PC accuracy (%)","ordinary_direct_per_ki":"Ordinary direct redirects / 1k inst.",
                            "late_direct_recovery_per_ki":"Direct corrections / 1k inst."}),
        ("10_redirects", {"early_per_ki":"Early / 1k inst.", "late_conditional_recovery_per_ki":"Corrections / 1k inst.",
                         "ordinary_conditional_per_ki":"Ordinary branches / 1k inst.", "ordinary_indirect_per_ki":"Indirect / 1k inst.",
                         "system_per_ki":"System redirects / 1k inst."}),
        ("11_recovery", {"recovery_latency":"Mean recovery (cycles)", "recovery_occupancy":"Recovery occupancy (%)",
                         "recovery_censored":"Censored intervals"}),
        ("12_imem", {"requests_per_ki":"IMEM requests / 1k inst.", "discards_per_ki":"Discards / 1k inst."}),
        ("17_stalls", {"starvation_pct":"IFU starvation (%)", "exu_stall_pct":"EXU stall (%)"})]
    for name, columns in groups:
        chart(folder,name,data,columns,1 if name=="03_speedup" else 0 if name=="04_cycle_reduction" else None)
    jal = [r for r in data if r["mode"] == "BTFNT_JAL"]
    if jal:
        chart(folder, "15_jal_incremental", jal, {"speedup_vs_btfnt": "BTFNT cycles / BTFNT_JAL cycles"}, 1)
    for name,field,label in (("coremark","coremark_mhz","CoreMark / MHz"),("dhrystone21","dmips_mhz","DMIPS / MHz")):
        subset = [r for r in data if r["workload"]==name]
        if subset:
            chart(folder,"13_"+name,subset,{field:label+" (internal)"})
    profile = [r for r in data if r["mode"]=="OFF"]
    profile_fields = ["backward_taken","backward_nt","forward_taken","forward_nt"]
    fig, ax = plt.subplots(figsize=(8,3.8), layout="constrained")
    bottom = [0.]*len(profile)
    for key in profile_fields:
        pct = [100*r[key]/max(1,sum(r[k] for k in profile_fields)) for r in profile]
        ax.bar([r["workload"] for r in profile],pct,bottom=bottom,label=key.replace("_"," "))
        bottom = [x+y for x,y in zip(bottom,pct)]
    ax.set(ylabel="Share of conditional branches (%)", title="Retired branch profile · OFF · MAX/AHB")
    ax.tick_params(axis="x",labelrotation=15)
    ax.legend(fontsize=8, loc="upper left", bbox_to_anchor=(1,1))
    for ext in ("svg","png"):
        fig.savefig(folder/f"16_branch_profile.{ext}", dpi=210, metadata={"Date":None} if ext == "svg" else None)
    plt.close(fig)
    table(folder/"16_branch_profile.csv",[{k:r[k] for k in ["workload",*profile_fields]} for r in profile])
    if len(bases)>len(profile):
        memory_plot(folder,rows)
    write(out,rows,tests)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    out = parser.parse_args().input
    manifest = json.loads((out/"manifest.json").read_text())
    render(out,len(manifest["images"]))
