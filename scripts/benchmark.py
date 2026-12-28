#!/usr/bin/env python3
"""Measure local AArch64 inverse implementations on the current device."""
import argparse
import csv
import os
import random
import re
import subprocess
import tempfile
import time
from pathlib import Path

from dependencies import BENCH, DEPS, RUSTC, SOURCES, competitors, fastp_link, go_env
from fields import BUILD, CACHE, CC, MAC, ROOT, assemble, gmp_flags, run, selected, sha

MAIN = int("77665544332211000f1e2d3c4b5a6978fedcba98765432100123456789abcdef", 16)
COLUMNS = ("cpu core field implementation workload profile layout round order warmup samples "
           "batch p10 median p90 rejected vectors origin compiler gmp rust go status").split()


def cases(spec, path, quick, own=False):
    p = int(spec["modulus"], 16)
    width = spec["limbs"] * 8
    seed = int(spec["field"][1:], 16)
    rng = random.Random(seed)
    fixed = MAIN if width == 32 else rng.randrange(p//2, p)
    data = [fixed, 1, p-1] + [rng.randrange(1, p) for _ in range(1000 if quick else 16384)]
    for bit in range(p.bit_length()):
        for d in (-1, 0, 1):
            x = (1 << bit) + d
            if 0 < x < p:
                data.extend((x, p-x))
    unique = dict.fromkeys(data)
    if own:
        unique[(1 << (8*width))-1] = None
    with path.open("wb") as fp:
        for x in unique:
            fp.write(x.to_bytes(width, "little"))
            fp.write((pow(x, -1, p) if x % p else 0).to_bytes(width, "little"))
    return len(unique)


def detect_cpu():
    if MAC:
        try:
            brand = subprocess.check_output(["sysctl", "-n", "machdep.cpu.brand_string"],
                                            text=True, stderr=subprocess.DEVNULL)
        except (OSError, subprocess.CalledProcessError):
            return "generic"
        return "apple-m4" if brand.strip().startswith("Apple M4") else "generic"
    info = Path("/proc/cpuinfo").read_text()
    part = re.search(r"CPU part\s*:\s*(0x[0-9a-f]+)", info)
    return {"0xd08": "cortex-a72", "0xd0b": "cortex-a76"}.get(part[1] if part else "", "generic")


def pin():
    if not MAC:
        os.sched_setaffinity(0, {int(os.environ.get("PIN") or max(os.sched_getaffinity(0)))})


def version(cmd, env=None):
    try:
        s = subprocess.check_output(cmd, text=True, stderr=subprocess.DEVNULL, env=env)
        return re.search(r"\b(?:go)?(\d+\.\d+(?:\.\d+)?)\b", s)[1]
    except (OSError, subprocess.SubprocessError, TypeError):
        return "unknown"


def link(spec, items, dest, n, batch, reverse, own):
    dest.parent.mkdir(parents=True, exist_ok=True)
    entries = "".join(f'ENTRY("{name}", {symbol})\n' for name, symbol, _ in items)
    (dest.parent / "entries.inc").write_text(entries)
    files = list(dict.fromkeys(o for _, _, objs in items for o in objs))
    objects = [o for o in files if o.suffix != ".a"]
    libs = []
    if "mpn_sec_invert" in entries or "mpz_invert" in entries:
        libs = ["-DWITH_GMP", *gmp_flags()]
    libs += fastp_link(spec, [name for name, _, _ in items])
    # cgo's temporary archive must follow its C callers in both orders.
    libs += [o for o in files if o.suffix == ".a"]
    common = [BENCH / "benchmark.c", BENCH / ("apple_pmu.c" if MAC else "linux_pmu.c"),
              BENCH / "empty.S"]
    run(*CC, "-O3", "-Wall", "-Wextra", "-I", dest.parent, "-DLIMBS="+str(spec["limbs"]),
        f"-DBATCH={batch}", f"-DCASES={n}", *(["-DOWN_ONLY"] if own else []),
        *common, *(objects[::-1] if reverse else objects),
        *libs, *([] if MAC else ["-no-pie", "-Wl,-z,noexecstack"]), "-o", dest)
    return dest


def measure(exe, data, core, mode, samples, warm):
    """Restart the whole repetition if macOS keeps scheduling the wrong cluster."""
    for attempt in range(6):
        result = subprocess.run([exe, data, core, mode, str(samples), str(warm)],
                                capture_output=True, text=True)
        if not result.returncode:
            return result.stdout.splitlines()
        error = result.stderr.strip()
        if not MAC or error != "Could not collect a batch on the requested core type" or attempt == 5:
            raise SystemExit(error or f"Measurement failed with status {result.returncode}")
        print(f"Discarded repetition on the wrong cluster. Retrying {core} {mode}.", flush=True)
        time.sleep(1 << attempt)


def benchmark(args, report, spec, variants):
    field = spec["field"]
    obj = CACHE / "objects" / field
    out = CACHE / "binaries" / field
    out.mkdir(parents=True, exist_ok=True)
    warm, samples, batch, rounds = (5, 51, 100, 1) if args.quick else (20, 501, 1000, 3)
    data = out / "cases.bin"
    n = cases(spec, data, args.quick, not args.external)
    items = []
    meta = dict(cpu=args.cpu, field=field, profile="quick" if args.quick else "full",
                warmup=warm, samples=samples, batch=batch, vectors=sha(data.read_bytes()),
                layout="isolated" if args.isolated else "paired",
                compiler=version([*CC, "--version"]), rust="-", gmp="-", go="-")
    origins = {}
    for v in variants:
        name = v["id"]
        symbol = "bench_"+name
        items.append((name, symbol, [assemble(v, obj / (name+".o"), symbol)]))
        origins[name] = v["text_sha256"]
    if args.external:
        meta["rust"] = os.getenv("RUST_VERSION") or version([RUSTC, "--version"])
        meta["go"] = os.getenv("GO_VERSION") or version(["go", "version"], go_env())
        meta["gmp"] = version(["pkg-config", "--modversion", "gmp"])
        for name, symbol, objects in competitors(spec, args.cpu, obj, args.work):
            if not symbol:
                report.writerow(dict(meta, implementation=name, status="skip"))
                continue
            items.append((name, symbol, objects))
            origins[name] = DEPS[SOURCES[name]]["revision"] if name in SOURCES else meta["gmp"]
    groups = [[i] for i in items] if args.isolated else [items]
    orders = ["forward"] if args.quick or args.isolated else ["forward", "reverse"]
    for group in groups:
        binaries = {}
        for order in orders:
            dest = out / (group[0][0] if args.isolated else "paired") / order
            exe = link(spec, group, dest, n, batch, order == "reverse", not args.external)
            run(exe, data, "-", "check", "3", "0")
            binaries[order] = exe
        print(f"{field} checked {len(group)} implementations against {n} vectors per executable", flush=True)
        if args.check_only:
            continue
        schedule = [(i+1, order, w) for i in range(rounds) for order in orders
                    for w in (["fixed"] if args.quick else ["fixed", "stream", "chain"])]
        if not args.quick:
            schedule.extend((1, "forward", w) for w in ("one", "p-minus-one"))
            if not args.external:
                schedule.append((1, "forward", "width-max"))
        for core in args.cores:
            for i, order, mode in schedule:
                lines = measure(binaries[order], data, core, mode, samples, warm)
                if len(lines) != len(group) or {s.split()[0] for s in lines} != {x[0] for x in group}:
                    raise ValueError("Incomplete samples")
                for line in lines:
                    name, lo, mid, hi, rejected = line.split()
                    if not 0 < float(lo) <= float(mid) <= float(hi) < 1e10:
                        raise ValueError(line)
                    report.writerow(dict(meta, core=core, implementation=name,
                                         workload=mode, round=i, order=order, p10=lo, median=mid,
                                         p90=hi, rejected=rejected, origin=origins[name], status="ok"))
                print(field, core, i, order, mode, " ".join(
                    f"{s.split()[0]}={float(s.split()[2]):.1f}" for s in lines), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("quick", "external", "isolated", "check-only"):
        parser.add_argument("--"+key, action="store_true")
    args = parser.parse_args()
    args.cpu = os.getenv("CPU") or detect_cpu()
    if args.cpu not in (("apple-m4", "generic") if MAC else ("cortex-a72", "cortex-a76", "generic")):
        parser.error("Unknown CPU target. Omit CPU to use automatic selection.")
    core = os.getenv("CORE")
    args.cores = ([core] if core else ["P", "E"]) if MAC else ["linux"]
    if MAC and set(args.cores) - {"P", "E"}:
        parser.error("Choose CORE=P or CORE=E")
    pin()
    BUILD.mkdir(exist_ok=True)
    dest = BUILD / "benchmark.csv"
    CACHE.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=CACHE) as work:
        args.work = Path(work)
        tmp = Path(work) / "benchmark.csv"
        with tmp.open("w", buffering=1) as f:
            report = csv.DictWriter(f, COLUMNS, lineterminator="\n")
            report.writeheader()
            for spec, variants in selected(os.getenv("FIELD"), os.getenv("IMPL")):
                benchmark(args, report, spec, variants)
        if not args.check_only:
            tmp.replace(dest)
            print("Completed", dest.relative_to(ROOT))


if __name__ == "__main__":
    main()
