"""Field manifests, object identity checks and common compiler helpers."""
import hashlib
import json
import os
import platform
import re
import shlex
import struct
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"
CACHE = ROOT / "bench-build"
MAC = platform.system() == "Darwin"
CC = shlex.split(os.environ.get("CC", "cc"))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(*cmd, **kw):
    return subprocess.run(cmd, check=True, **kw)


def text_section(blob):
    """Return the instructions of a standalone little-endian arm64 object."""
    if blob[:6] == b'\x7fELF\x02\x01' and struct.unpack_from('<HH', blob, 16) == (1, 183):
        offset, = struct.unpack_from('<Q', blob, 40)
        size, count, index = struct.unpack_from('<HHH', blob, 58)
        sections = [struct.unpack_from('<IIQQQQIIQQ', blob, offset+i*size) for i in range(count)]
        names = sections[index][4]
        for i, s in enumerate(sections):
            if blob.startswith(b'.text\0', names+s[0]):
                if any(t[1] in (4, 9) and t[7] == i for t in sections):
                    raise ValueError("unexpected text relocation")
                return blob[s[4]:s[4]+s[5]]
    elif struct.unpack_from('<II', blob) == (0xfeedfacf, 0x100000c):
        off = 32
        for _ in range(struct.unpack_from('<I', blob, 16)[0]):
            cmd, size = struct.unpack_from('<II', blob, off)
            if cmd == 0x19:
                for i in range(struct.unpack_from('<I', blob, off+64)[0]):
                    section = off+72+80*i
                    if blob.startswith(b'__text\0', section):
                        n, pos, _, _, rel = struct.unpack_from('<QIIII', blob, section+40)
                        if rel:
                            raise ValueError("unexpected Mach-O text relocation")
                        return blob[pos:pos+n]
            off += size
    raise ValueError("missing AArch64 text section")


def load_fields():
    result = {}
    for path in sorted((ROOT / "fields").glob("*.json")):
        field = json.loads(path.read_text())
        name = field["field"]
        p = int(field["modulus"], 16)
        if (name != path.stem or not re.fullmatch("p[0-9]+", name) or
                field["symbol"] != "invert_"+name or not re.fullmatch(r"invert\w+", field["alias"]) or
                p.bit_length() != field["bits"] or (p.bit_length()+63)//64 != field["limbs"]):
            raise ValueError(f"Bad field definition in {path}")
        seen, names = set(), set()
        for v in field["implementations"]:
            tag = v["id"]
            if (not re.fullmatch("[0-9a-f]{12}", tag) or tag in seen
                    or v["name"] in names or not re.fullmatch(r"[a-z0-9_]+", v["name"])
                    or v["path"] != f"asm/aarch64/{name}/invert_{name}_{tag}.S"):
                raise ValueError(f"Invalid or duplicate id {tag}")
            for key in ("import_sha256", "upstream_sha256", "sha256", "text_sha256"):
                if key == "upstream_sha256" and v[key] is None:
                    continue
                if not re.fullmatch("[0-9a-f]{64}", v[key]):
                    raise ValueError(f"Invalid {key} for {tag}")
            if v["upstream_sha256"] and not v["upstream_sha256"].startswith(tag):
                raise ValueError(f"Id and upstream digest disagree for {tag}")
            seen.add(tag)
            names.add(v["name"])
        if not seen or "generic" not in field["defaults"] or not set(field["defaults"].values()) <= seen:
            raise ValueError(f"Missing default implementation of {name}")
        result[name] = field
    if not result:
        raise ValueError("No field manifests")
    return result


def selected(field=None, impl=None):
    choices = []
    for name, spec in load_fields().items():
        if field and name != field:
            continue
        variants = [v for v in spec["implementations"] if not impl or impl in (v["id"], v["name"])]
        if variants:
            choices.append((spec, variants))
    if not choices:
        raise SystemExit("Unknown FIELD or IMPL")
    return choices


def assemble(v, dest, symbol=None, cc=None):
    src = ROOT / v["path"]
    if sha(src.read_bytes()) != v["sha256"]:
        raise ValueError(f"Source digest mismatch: {src.name}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    flags = ["-DINVERT_SYMBOL="+symbol] if symbol else []
    run(*(cc or CC), *flags, "-c", src, "-o", dest)
    code = text_section(dest.read_bytes())
    if not code or sha(code) != v["text_sha256"]:
        raise ValueError(f"Instruction digest mismatch: {src.name}")
    return dest


def defines(spec):
    return [f"-DLIMBS={spec['limbs']}", '-DPRIME_HEX="'+spec["modulus"]+'"',
            "-DINVERT="+spec["symbol"]]


def gmp_flags():
    try:
        return shlex.split(subprocess.check_output(
            ["pkg-config", "--cflags", "--libs", "gmp"], text=True, stderr=subprocess.DEVNULL))
    except (OSError, subprocess.CalledProcessError):
        return ["-lgmp"]
