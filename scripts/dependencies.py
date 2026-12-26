"""Build the optional comparisons from pinned, content-checked snapshots."""
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

from fields import CACHE, CC, MAC, ROOT, defines, gmp_flags, run, sha

BENCH = ROOT / "bench"
ADAPTERS = BENCH / "adapters"
DEPS = json.loads((BENCH / "dependencies.json").read_text())
RUSTC = shutil.which("rustc") or Path.home() / ".cargo/bin/rustc"


def fetch(name):
    dep = DEPS[name]
    src = CACHE / "sources" / name
    if not src.is_dir():
        if os.getenv("OFFLINE") == "1":
            raise FileNotFoundError("not cached (OFFLINE=1)")
        src.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.TemporaryDirectory(dir=src.parent) as d:
            repo = Path(d) / "repo"
            git = ["git", "-C", repo]
            run("git", "init", "-q", repo)
            run(*git, "fetch", "--no-tags", "--depth=1", dep["url"], dep["revision"],
                env=dict(os.environ, GIT_TERMINAL_PROMPT="0"), timeout=240)
            if subprocess.check_output([*git, "rev-parse", "FETCH_HEAD"], text=True).strip() != dep["revision"]:
                raise ValueError(f"{name} unexpected revision")
            run(*git, "checkout", "-q", "--detach", "FETCH_HEAD")
            repo.rename(src)
    # Only the exact files in the manifest can enter the build.
    path = CACHE / "cache" / name / dep["revision"]
    for rel, digest in dep["files"].items():
        data = (src / rel).read_bytes()
        if sha(data) != digest:
            raise ValueError(f"{name}/{rel} checksum mismatch")
        dst = path / rel
        dst.parent.mkdir(exist_ok=True, parents=True)
        dst.write_bytes(data)
    return path


def compile_rust(root, out, cpu):
    with tempfile.TemporaryDirectory(dir=out.parent) as d:
        src = Path(d) / "crrl.rs"
        shutil.copyfile(ADAPTERS / "crrl.rs", src)
        shutil.copytree(root / "src/backend/w64", src.parent / "w64")
        run(RUSTC, "--edition=2018", "--crate-type=lib", "--emit=obj", "-Cpanic=abort",
            "-Copt-level=3", "-Ctarget-cpu="+cpu, "-Ccodegen-units=1",
            "--cfg", 'feature="gf25519"', src, "-o", out)


def build(name, spec, cpu, obj):
    field = spec["field"]
    root = fetch(name) if name in DEPS else None
    dest = obj / name
    dest.mkdir(parents=True, exist_ok=True)
    objects = []

    def add(src, *flags):
        o = dest / (src.stem+".o")
        run(*CC, "-O3", "-DNDEBUG", "-mcpu="+cpu, *flags, "-c", src, "-o", o)
        objects.append(o)

    if name == "s2n":
        path = "curve25519" if field == "p25519" else field
        symbol = "bignum_inv_"+field
        add(root / "arm" / path / (symbol+".S"), "-I", root / "include")
    elif name == "nath":
        symbol = "nath_inverse"
        path = root / "crypto_pow/inv25519/arm64-safegcdneon"
        add(ADAPTERS / "nath.S")
        add(path / "table.c", "-I", ADAPTERS)
        asm = path / "asm.S"
        if MAC:
            text = re.sub(r"(?m)^\.section\s+\.note.*$", "", asm.read_text())
            asm = dest / "asm.S"
            asm.write_text(text)
        add(asm, "-I", ADAPTERS)
    elif name == "blst":
        symbol = "blst_inverse"
        path = root / "build" / ("mach-o" if MAC else "elf")
        for src in ("ct_inverse_mod_256-armv8.S", "mul_mont_256-armv8.S"):
            add(path / src)
        add(ADAPTERS / "blst.c")
    elif name == "wolfssl":
        symbol = "wolf_inverse"
        add(root / "wolfcrypt/src/port/arm/armv8-curve25519.S", "-I", root,
            "-DWOLFSSL_ARMASM", "-DHAVE_CURVE25519", "-DNO_RSA")
        add(ADAPTERS / "wolfssl.c")
    elif name == "libsodium":
        symbol = "sodium_inverse"
        path = root / "src/libsodium"
        ref = path / "crypto_core/ed25519/ref10"
        add(ADAPTERS / "libsodium.c", "-I", path / "include/sodium", "-I", ref,
            "-I", ref / "fe_51", "-DHAVE_TI_MODE", "-DHAVE_INLINE_ASM",
            "-DNATIVE_LITTLE_ENDIAN", "-DDEV_MODE", "-DCONFIGURED=1", "-DNO_QUIRKS")
    elif name == "crrl":
        symbol = "crrl_inverse"
        out = dest / "crrl.o"
        if os.getenv("CRRL_OBJECT"):
            shutil.copyfile(os.environ["CRRL_OBJECT"], out)
        else:
            compile_rust(root, out, cpu)
        objects.append(out)
    elif name == "gmp":
        flags = gmp_flags()
        add(ADAPTERS / "gmp.c", *defines(spec), *(f for f in flags if f.startswith("-I")))
        run(*CC, *objects, "-x", "c", "-", *flags, "-o", dest / "probe",
            input=b"int main(void){return 0;}\n")
        return [("mpn_sec_invert", "gmp_sec", objects), ("mpz_invert", "gmp_var", objects)]
    else:
        raise ValueError(name)
    return [(name, symbol, objects)]


def competitors(spec, cpu, obj):
    for name in [k for k, d in DEPS.items() if spec["field"] in d["fields"]] + ["gmp"]:
        try:
            yield from build(name, spec, cpu, obj)
        except (OSError, subprocess.SubprocessError) as e:
            print(f"SKIP {name} ({type(e).__name__}). Check source cache and build dependencies.",
                  flush=True)
            yield name, "", []
