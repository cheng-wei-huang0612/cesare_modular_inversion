"""Build standalone objects or exercise selected manifest entries."""
import os
import shutil
import subprocess
import sys

from benchmark import pin
from fields import BUILD, CC, MAC, ROOT, assemble, defines, gmp_flags, run, selected


def build(spec, variants):
    cpu = os.getenv("CPU", "generic")
    defaults = spec["defaults"]
    chosen = defaults.get(cpu, defaults["generic"])
    for v in variants:
        if os.getenv("IMPL") or v["id"] == chosen:
            dest = BUILD / (spec["symbol"]+".o")
            assemble(v, dest)
            print(f"{v['path']} -> {dest.relative_to(ROOT)}")
            return
    raise ValueError("No matching implementation")


def available(header, flags):
    return subprocess.run([*CC, "-x", "c", "-", *flags, "-o", os.devnull],
                          input=f"#include <{header}>\nint main(void){{return 0;}}\n",
                          text=True, stderr=subprocess.DEVNULL).returncode == 0


def check(task, spec, v):
    path = BUILD / "tests" / spec["field"] / v["id"]
    obj = assemble(v, path / "invert.o")
    print(f"{task} {spec['field']} {v['id']} ({v['name']})", flush=True)
    exe = path / task
    cmd = [*CC, "-O3", "-Wall", "-Wextra", "-Werror", "-Iinclude", "-Ibench",
           *defines(spec), f"-DPRIME_BITS={int(spec['modulus'], 16).bit_length()}", obj,
           "-o", exe]
    if task == "test":
        run(*cmd, "tests/correctness.c", "tests/abi.S", *gmp_flags())
        run(exe, os.getenv("TESTS") or "1000000", os.getenv("SEED") or "0x25519")
    elif task == "valgrind":
        run(*cmd, "tests/valgrind.c")
        run("valgrind", "--tool=memcheck", "--quiet", "--error-exitcode=99", exe)
        print("PASS Memcheck", flush=True)
    elif task == "welch":
        run(*cmd, "tests/welch.c", "bench/apple_pmu.c" if MAC else "bench/linux_pmu.c", "-lm")
        cores = [os.getenv("CORE")] if os.getenv("CORE") else ["P", "E"]
        review = False
        for core in cores if MAC else ["linux"]:
            if MAC and core not in ("P", "E"):
                raise SystemExit("Expected CORE=P or CORE=E")
            status = []
            for mode in ("control", "screen"):
                print(core, mode, end=" ", flush=True)
                status.append(subprocess.run([exe, core, mode]).returncode)
            if status[0] or status[1] not in (0, 1):
                print("INCONCLUSIVE timing control or measurement failed", flush=True)
                review = True
            elif status[1]:
                print("REVIEW fixed versus random", flush=True)
                review = True
        return review
    else:
        raise ValueError(task)
    return False


def main(task):
    choices = selected(os.getenv("FIELD"), os.getenv("IMPL"))
    if task == "test" and not available("gmp.h", gmp_flags()):
        raise SystemExit("GMP development headers and library are required for make test. "
                         "Check pkg-config, CPATH and LIBRARY_PATH.")
    if task == "welch":
        pin()
    if task == "valgrind" and (MAC or not shutil.which("valgrind") or
                               not available("valgrind/memcheck.h", [])):
        print("SKIP Valgrind requires Linux, valgrind and the Memcheck headers")
        return
    failures = 0
    for spec, variants in choices:
        if task == "build":
            build(spec, variants)
        elif task == "list":
            for v in variants:
                print(spec["field"], v["id"], v["name"], v["status"], v["path"])
        else:
            for v in variants:
                failures += check(task, spec, v)
    if failures:
        raise SystemExit(f"{failures} implementation(s) need review")


if __name__ == "__main__":
    main(sys.argv[1])
