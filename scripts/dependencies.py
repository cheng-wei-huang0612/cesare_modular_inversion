"""Build the optional comparisons from pinned, content-checked snapshots."""
import gzip
import json
import os
import re
import shutil
import subprocess
import tempfile
import time
import urllib.request
from http.client import HTTPException
from pathlib import Path

from fields import CACHE, CC, MAC, ROOT, defines, gmp_flags, run, sha

BENCH = ROOT / "bench"
ADAPTERS = BENCH / "adapters"
DEPS = json.loads((BENCH / "dependencies.json").read_text())
RUSTC = shutil.which("rustc") or Path.home() / ".cargo/bin/rustc"
FASTP = ("fastp_neon", "fastp_go_arm64", "fastp_c", "fastp_rust", "fastp_go")
FASTP_NOTE = "notes/000002-fast-p521-p384"
SOURCES = {entry: key for key in DEPS for entry in (FASTP if key == "fastp" else [key])}


def download(dep, rel):
    """Fetch a single pinned file. Never fall back to a repository checkout."""
    repo = dep["url"].removesuffix(".git")
    if repo.startswith("https://github.com/"):
        base = repo.replace("github.com", "raw.githubusercontent.com", 1)
    elif repo.startswith("https://salsa.debian.org/"):
        base = repo + "/-/raw"
    else:
        raise ValueError("Unsupported dependency host")
    url = f'{base}/{dep["revision"]}/{rel}'
    request = urllib.request.Request(url, headers={"Accept-Encoding": "gzip"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(request, timeout=45) as response:
                body = (gzip.GzipFile(fileobj=response)
                        if response.headers.get("Content-Encoding") == "gzip" else response)
                # The largest pinned file is one half of the NEON assembly.
                limit = 4 * 1024 * 1024
                data = body.read(limit + 1)
                if len(data) > limit:
                    raise ValueError(f"Unexpected file size for {rel}")
                return data
        except (OSError, HTTPException, EOFError) as err:
            if attempt == 2:
                raise OSError(f"Could not fetch {rel}") from err
            time.sleep(1 << attempt)


def fetch(name):
    dep = DEPS[name]
    src = CACHE / "sources" / name
    local = os.getenv("FASTP_SRC") if name == "fastp" else None
    # Only the exact files in the manifest can enter the build.
    path = CACHE / "cache" / name / dep["revision"]
    for rel, digest in dep["files"].items():
        source = src / rel
        missing = not source.is_file()
        if not missing:
            data = source.read_bytes()
        elif local:
            data = (Path(local) / rel).read_bytes()
        elif os.getenv("OFFLINE") == "1":
            raise FileNotFoundError(f"{name}/{rel} not cached (OFFLINE=1)")
        else:
            data = download(dep, rel)
        if sha(data) != digest:
            raise ValueError(f"{name}/{rel} checksum mismatch")
        if missing:
            source.parent.mkdir(exist_ok=True, parents=True)
            with tempfile.TemporaryDirectory(dir=source.parent) as tmp:
                pending = Path(tmp) / "source"
                pending.write_bytes(data)
                pending.replace(source)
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


def compile_fastp_rust(root, out, cpu):
    with tempfile.TemporaryDirectory(dir=out.parent) as d:
        src = Path(d) / "fastp.rs"
        shutil.copyfile(ADAPTERS / src.name, src)
        for f in ("other.rs", "modulus.rs"):
            shutil.copyfile(root / FASTP_NOTE / "code/small/rust/src" / f, src.parent / f)
        run(RUSTC, "--edition=2021", "--crate-type=lib", "--emit=obj", "-Cpanic=abort",
            "-Copt-level=3", "-Ctarget-cpu="+cpu, "-Ccodegen-units=1", src, "-o", out)


def go_env():
    return dict(os.environ, CGO_ENABLED="1", CC=" ".join(CC), GOARM64="v8.0", GOFLAGS="",
                GOWORK="off", GOTOOLCHAIN="local", GOPROXY="off", GOSUMDB="off",
                GOCACHE=os.getenv("GOCACHE") or str(CACHE / "objects/go-cache"))


def compile_fastp_go(root, out):
    with tempfile.TemporaryDirectory(dir=out.parent) as d:
        src = Path(d) / "go"
        shutil.copytree(ADAPTERS / "fastp_go", src)
        for f in ("modulus.go", "invert_arm64.go", "invert_arm64.s"):
            shutil.copyfile(root / FASTP_NOTE / "go" / f, src / "fastp" / f)
        archive = src / "fastp.a"
        run("go", "build", "-trimpath", "-buildmode=c-archive", "-ldflags=-s -w",
            "-o", archive.resolve(), ".", cwd=src, env=go_env())
        archive.replace(out)


def fastp_comparisons(root, cpu, work):
    """Both fields use the same objects. Only the final C bridge selects the prime."""
    code = root / FASTP_NOTE / "code"
    common = work / "modulus.o"
    flags = [*CC, "-O3", "-DNDEBUG", "-mcpu="+cpu, "-c"]
    if not common.exists():
        run(*flags, code / "small/c/modulus.c", "-o", common)
    asm, detect = work / "machine.o", work / "cpu.o"
    try:
        if not (asm.exists() and detect.exists()):
            machine = work / "machine_aarch64.S"
            machine.write_bytes(b"".join((code / "parts" / f"machine_aarch64.{i}").read_bytes()
                                         for i in (1, 2)))
            run(*flags, "-DFASTP_NO_SVE", "-I", code / "small/asm", machine, "-o", asm)
            run(*flags, code / "small/c/cpu.c", "-o", detect)
    except (OSError, subprocess.SubprocessError) as e:
        print(f"SKIP FastP NEON ({type(e).__name__}). Check the AArch64 assembler.", flush=True)
        yield "fastp_neon", "", []
    else:
        yield "fastp_neon", "bench_fastp_neon", [common, asm, detect]
    yield "fastp_c", "bench_fastp_c", [common]
    for language, entries in (("rust", ["fastp_rust"]), ("go", ["fastp_go_arm64", "fastp_go"])):
        out = work / ("rust.o" if language == "rust" else "fastp_go.a")
        override = os.getenv("FASTP_RUST_OBJECT" if language == "rust" else "FASTP_GO_ARCHIVE")
        try:
            if not out.exists():
                if override:
                    shutil.copyfile(override, out)
                elif language == "rust":
                    compile_fastp_rust(root, out, cpu)
                else:
                    compile_fastp_go(root, out)
        except (OSError, subprocess.SubprocessError) as e:
            print(f"SKIP FastP {language} ({type(e).__name__}). Check the installed compiler.",
                  flush=True)
            for name in entries:
                yield name, "", []
        else:
            for name in entries:
                yield name, "bench_"+name, [common, out] if language == "rust" else [out]


def fastp_link(spec, names):
    active = set(names).intersection(FASTP)
    if not active:
        return []
    prime = int(spec["modulus"], 16)
    words = ",".join(f"0x{prime >> (64*i) & ((1<<64)-1):x}ULL" for i in range(spec["limbs"]))
    root = CACHE / "cache/fastp" / DEPS["fastp"]["revision"] / FASTP_NOTE
    flags = ["-DWITH_FASTP", f'-DBITS={spec["bits"]}', "-DPRIME_WORDS="+words,
             "-I", root / "code/small/c", ADAPTERS / "fastp.c"]
    if active & {"fastp_go", "fastp_go_arm64"}:
        flags += ["-DWITH_FASTP_GO", "-pthread"]
        if not MAC:
            flags += ["-ldl"]
    for name in ("fastp_c", "fastp_neon", "fastp_rust"):
        if name in active:
            flags.append("-DWITH_"+name.upper())
    return flags


def build(name, spec, cpu, obj, work):
    field = spec["field"]
    root = fetch(name) if name in DEPS else None
    if name == "fastp":
        return fastp_comparisons(root, cpu, work)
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


def competitors(spec, cpu, obj, work):
    for name in [k for k, d in DEPS.items() if spec["field"] in d["fields"]] + ["gmp"]:
        try:
            yield from build(name, spec, cpu, obj, work)
        except (OSError, subprocess.SubprocessError) as e:
            print(f"SKIP {name} ({type(e).__name__}). Check source cache and build dependencies.",
                  flush=True)
            yield name, "", []
