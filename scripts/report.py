"""Validate and summarize PMU run quantiles. Never copy arbitrary metadata."""
import argparse
import csv
import itertools
import re
import tempfile
from collections import defaultdict
from pathlib import Path
from statistics import median

from benchmark import COLUMNS, cases
from dependencies import DEPS, SOURCES
from fields import BUILD, ROOT, load_fields, sha

LABELS = {("cortex-a72", "linux"): "Cortex-A72", ("cortex-a76", "linux"): "Cortex-A76",
          ("apple-m4", "P"): "M4 P", ("apple-m4", "E"): "M4 E"}
PRIMARY = ("fixed", "stream", "chain")
CONTROLS = ("one", "p-minus-one", "width-max")
GMP = ("mpn_sec_invert", "mpz_invert")
LEGACY_COLUMNS = [k for k in COLUMNS if k != "go"]
SUMMARY = ("cpu core field implementation workload profile layout runs median min max "
           "spread_percent median_p10 median_p90").split()


def required(spec):
    return ({v["id"] for v in spec["implementations"]} | set(GMP) |
            {k for k, src in SOURCES.items() if spec["field"] in DEPS[src]["fields"]})


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def validate(row, specs):
    field, name = row["field"], row["implementation"]
    require(field in specs and row["status"] in {"ok", "skip"}, "Unknown field or status")
    if row["status"] == "skip":
        require(name == "gmp" or name in DEPS or name in SOURCES, "Unknown skipped dependency")
        return
    require(name in required(specs[field]), "Unknown implementation")
    require((row["cpu"], row["core"]) in LABELS or
            (row["cpu"] == "generic" and row["core"] in {"P", "E", "linux"}), "Unknown platform")
    require(row["profile"] in {"full", "quick"} and row["layout"] in {"paired", "isolated"},
            "Invalid measurement protocol")
    quick = row["profile"] == "quick"
    require(tuple(row[k] for k in ("warmup", "samples", "batch")) ==
            (("5", "51", "100") if quick else ("20", "501", "1000")), "Wrong measurement budget")
    require(row["workload"] in (("fixed",) if quick else PRIMARY+CONTROLS), "Unknown workload")
    require(re.fullmatch("[a-f0-9]{64}", row["vectors"]), "Missing vector digest")
    for key in ("compiler", "rust", "gmp", "go"):
        require(re.fullmatch(r"(?:-|unknown|[0-9]{1,4}(?:\.[0-9]{1,4}){1,2})", row[key]),
                "Unexpected version field")
    if name in SOURCES:
        expected = DEPS[SOURCES[name]]["revision"]
    elif name in GMP:
        expected = row["gmp"]
    else:
        expected = next(v["text_sha256"] for v in specs[field]["implementations"] if v["id"] == name)
    require(row["origin"] == expected, "Implementation digest or revision mismatch")
    require(re.fullmatch("[0-9]+", row["rejected"]), "Invalid rejection count")
    for key in ("p10", "median", "p90"):
        require(re.fullmatch(r"[0-9]+\.[0-9]{6}", row[key]), "Invalid quantile")
    require(0 < float(row["p10"]) <= float(row["median"]) <= float(row["p90"]) < 1e10,
            "Invalid quantile order")


def expected_runs(profile, layout, own=False):
    if profile == "quick":
        return {("fixed", "1", "forward")}
    orders = ("forward", "reverse") if layout == "paired" else ("forward",)
    return (set(itertools.product(PRIMARY, ("1", "2", "3"), orders)) |
            {(w, "1", "forward") for w in CONTROLS if own or w != "width-max"})


def read_runs(files, complete=False):
    specs = load_fields()
    rows, skipped = [], set()
    groups, entries, versions = defaultdict(set), defaultdict(set), defaultdict(set)
    profiles, vectors = set(), defaultdict(set)
    for file in files:
        with file.open(newline="") as fp:
            reader = csv.DictReader(fp)
            require(reader.fieldnames in (COLUMNS, LEGACY_COLUMNS), "Unexpected CSV columns")
            for r in reader:
                require(None not in r and None not in r.values(), "Malformed row")
                r.setdefault("go", "-")
                validate(r, specs)
                f, name = r["field"], r["implementation"]
                if r["status"] == "skip":
                    skipped.add((f, name))
                    continue
                host = (r["cpu"], r["core"])
                profiles.add((r["profile"], r["layout"]))
                versions[host].add((r["compiler"], r["rust"], r["gmp"], r["go"]))
                vectors[f].add(r["vectors"])
                entries[host, f].add(name)
                key = (host, f, name)
                measurement = r["workload"], r["round"], r["order"]
                require(measurement not in groups[key], "Duplicate run")
                groups[key].add(measurement)
                rows.append(r)
    require(len(profiles) == 1, "Missing data or mixed protocols")
    require(all(len(s) == 1 for s in [*versions.values(), *vectors.values()]),
            "Toolchain or vector mismatch")
    protocol = next(iter(profiles))
    own = not skipped and not any(r["implementation"] in (*SOURCES, *GMP) for r in rows)
    require(all(group == expected_runs(*protocol, own) for group in groups.values()),
            "Missing rounds, orders or workloads")
    if complete:
        require(not skipped and protocol == ("full", "paired"), "Incomplete comparison")
        require(own == (complete == "own"), "Unexpected set of comparison adapters")
        for host, field in itertools.product(LABELS, specs):
            expected = ({v["id"] for v in specs[field]["implementations"]} if own
                        else required(specs[field]))
            require(entries[host, field] == expected, "Missing target or implementation")
        require(set(versions) == set(LABELS), "Unexpected public target")
        require(all(all(v not in ("unknown", "-") for v in next(iter(s))[:1 if own else 4])
                    for s in versions.values()),
                "Missing toolchain versions")
        with tempfile.TemporaryDirectory() as tmp:
            for field, spec in specs.items():
                path = Path(tmp) / field
                cases(spec, path, quick=False, own=own)
                require(vectors[field] == {sha(path.read_bytes())}, "Unexpected benchmark inputs")
    return rows, sorted(skipped)


def summarize(rows):
    groups = defaultdict(list)
    for r in rows:
        groups[tuple(r[k] for k in SUMMARY[:7])].append(r)
    for key, group in sorted(groups.items()):
        mids = [float(r["median"]) for r in group]
        mid = median(mids)
        yield dict(zip(SUMMARY[:7], key), runs=len(group), median=f"{mid:.6f}",
                   min=f"{min(mids):.6f}", max=f"{max(mids):.6f}",
                   spread_percent=f"{100*(max(mids)-min(mids))/mid:.3f}",
                   **{"median_"+k: f"{median(float(r[k]) for r in group):.6f}" for k in ("p10", "p90")})


def comparisons(summary):
    """Pair the lowest local and external medians within a workload and target."""
    specs = load_fields()
    pairs = defaultdict(list)
    for r in summary:
        if r["workload"] in PRIMARY and r["implementation"] != "mpz_invert":
            pairs[r["field"], r["cpu"], r["core"], r["workload"]].append(r)
    lines = []
    for (field, cpu, core, mode), group in sorted(pairs.items()):
        local = {v["id"]: v["name"] for v in specs[field]["implementations"]}
        ordered = sorted(group, key=lambda r: float(r["median"]))
        a = next((r for r in ordered if r["implementation"] in local), None)
        b = next((r for r in ordered if r["implementation"] not in local), None)
        if not a or not b:
            continue
        delta = 100 * (1 - float(a["median"]) / float(b["median"]))
        overlap = max(float(a["min"]), float(b["min"])) <= min(float(a["max"]), float(b["max"]))
        label = LABELS.get((cpu, core), "Generic "+core)
        lines.append(f'| {field} | {label} | {mode} | {local[a["implementation"]]} | '
                     f'{b["implementation"]} | {delta:+.2f}% | {"yes" if overlap else "no"} |')
    if not lines:
        return []
    return ["## Local and external medians", "",
            "Each row compares the lowest median in each group, excluding variable-time mpz_invert.",
            "Savings are 100 × (1 − local / external). Overlap refers to the two ranges of run medians.",
            "Review overlapping ranges and repeat close comparisons before changing a default.", "",
            "| Field | Core | Workload | Local | External | Cycle savings | Overlap |",
            "| --- | --- | --- | --- | --- | ---: | --- |", *lines, ""]


def markdown(summary, skipped):
    profile, layout = summary[0]["profile"], summary[0]["layout"]
    note = ("Variable-time mpz_invert is excluded from the external comparison."
            if any(r["implementation"] == "mpz_invert" for r in summary)
            else "Compare results collected with the same protocol and link layout.")
    lines = ["# AArch64 inversion measurements", "",
             f"Protocol **{profile}**, layout **{layout}**. Values are net hardware cycles per inversion.",
             "Each cell gives the median of run medians. Lower values indicate fewer cycles.",
             "Bold marks the lowest local median in each column for the main workloads.",
             note+" Timing results alone give no security guarantees.",
             "", "[Run quantiles](runs.csv) · [Medians and ranges](summary.csv)", ""]
    if skipped:
        lines += ["**Incomplete comparison.** Skipped " +
                  ", ".join(f"{field} {name}" for field, name in skipped) + ".", ""]
    if profile == "quick":
        lines += ["Smoke test only. Use the full paired protocol for comparisons.", ""]
    elif not skipped:
        lines += comparisons(summary)
    for f, spec in load_fields().items():
        entries = [r for r in summary if r["field"] == f]
        if not entries:
            continue
        lines += ["## "+f, ""]
        local = {v["id"]: v["name"] for v in spec["implementations"]}
        for mode in PRIMARY+CONTROLS:
            data = {(r["cpu"], r["core"], r["implementation"]): float(r["median"])
                    for r in entries if r["workload"] == mode}
            if not data:
                continue
            hosts = sorted({k[:2] for k in data},
                           key=lambda h: (list(LABELS).index(h) if h in LABELS else 99, h))
            names = [k for k in [*local, *SOURCES, *GMP] if any(key[2] == k for key in data)]
            best = {h: min((data[(*h, k)] for k in local if (*h, k) in data), default=None)
                    for h in hosts}
            top = " | ".join(LABELS.get(h, "Generic "+h[1]) for h in hosts)
            lines += ["### "+mode, "", "| Implementation | "+top+" |",
                      "| --- |"+" ---: |"*len(hosts)]
            for k in names:
                label = f"{local[k]} `{k}`" if k in local else k
                if k == "mpz_invert":
                    label += " (variable time)"
                cells = []
                for h in hosts:
                    value = data.get((*h, k))
                    cell = f"{value:,.2f}" if value is not None else "—"
                    if k in local and value == best[h] and mode in PRIMARY:
                        cell = "**"+cell+"**"
                    cells.append(cell)
                lines.append("| "+label+" | "+" | ".join(cells)+" |")
            lines.append("")
    return "\n".join(lines)


def save(path, columns, rows):
    with path.open("w", newline="") as fp:
        writer = csv.DictWriter(fp, columns, lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="*")
    parser.add_argument("--output", type=Path, default=BUILD/"report")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--complete", action="store_true", help="require the full four-platform matrix")
    group.add_argument("--complete-own", action="store_const", const="own", dest="complete",
                       help="require every local implementation on all four platforms")
    args = parser.parse_args()
    if not args.files:
        local = BUILD / "benchmark.csv"
        if local.exists():
            args.files = [local]
        else:
            suffix = "own/runs.csv" if args.complete == "own" else "runs.csv"
            snapshots = sorted((ROOT / "results").glob("20??-??-??/"+suffix))
            if not snapshots:
                parser.error("No results. Run a benchmark or supply a CSV file.")
            args.files = [snapshots[-1]]
            print("Using the published snapshot", args.files[0].relative_to(ROOT))
    rows, skipped = read_runs(args.files, args.complete)
    summary = list(summarize(rows))
    report = markdown(summary, skipped)
    dest = args.output
    dest.mkdir(parents=True, exist_ok=True)
    save(dest / "runs.csv", COLUMNS, rows)
    save(dest / "summary.csv", SUMMARY, summary)
    (dest / "README.md").write_text(report)
    print(f"Validated {len(rows)} run rows. See {dest.name}/README.md")


if __name__ == "__main__":
    main()
