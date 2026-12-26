#!/usr/bin/env python3
"""Verify published assembly hashes and the Pi 4 symbol-only import."""
import json
import platform
import re
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

from fields import CC, ROOT, assemble, load_fields, run, sha, text_section


def check_symbols(obj, names):
    prefix = "_" if obj.read_bytes()[:4] == bytes.fromhex("cffaedfe") else ""
    symbols = subprocess.check_output(["nm", "-g", obj], text=True).splitlines()
    expected = {prefix+name for name in names}
    entries = {line.split()[-1] for line in symbols if re.fullmatch(r"0+ T \w+", line)}
    if entries != expected or len(entries) != len(symbols):
        raise SystemExit(f"Unexpected public symbols in {obj.name}")


def check_code():
    specs = load_fields()
    variants = [(spec, v) for spec in specs.values() for v in spec["implementations"]]
    expected = {ROOT / v["path"] for _, v in variants}
    if set((ROOT / "asm").rglob("*.S")) != expected:
        raise SystemExit("Assembly inventory and field manifests differ")
    cc = CC if platform.machine() in ("arm64", "aarch64") else ["clang", "--target=aarch64-linux-gnu"]
    with tempfile.TemporaryDirectory() as temp:
        for spec, v in variants:
            obj = assemble(v, Path(temp) / "api.o", cc=cc)
            timed = assemble(v, Path(temp) / "timed.o", "bench_"+v["id"], cc)
            check_symbols(obj, [spec["symbol"], spec["alias"]])
            check_symbols(timed, ["bench_"+v["id"]])
            code = text_section(obj.read_bytes())
            if code != text_section(timed.read_bytes()):
                raise SystemExit("Benchmark code differs from library code")
            if v.get("proof"):
                proof = ROOT / "verification" / v["proof"]
                run(sys.executable, "-B", proof / "tools/check_target.py")
                if code != text_section((proof / "asm/turn_fold.elf").read_bytes()):
                    raise SystemExit("Proof and implementation bytes differ")
    return len(variants)


def main():
    count_files = check_code()
    record = json.loads((ROOT / 'provenance/pi4-import.json').read_text())
    with zipfile.ZipFile(ROOT / record['archive']) as z:
        raw = z.read('sources/' + record['output'])
    if sha(raw) != record['output_sha256']:
        raise SystemExit('Pi 4 publication hash mismatch')
    restored, count = re.subn(
        rb'\b_?invert25519\b',
        lambda match: b'_invert25519_x24_ff' if match.group().startswith(b'_') else b'invert25519_x24_ff',
        raw,
    )
    if count != record['transformation']['replacement_count'] or sha(restored) != record['upstream_sha256']:
        raise SystemExit('Pi 4 import changed more than public symbol tokens')
    provenance = (ROOT / record['slothy_provenance']).read_bytes()
    if sha(provenance) != record['slothy_provenance_sha256']:
        raise SystemExit('SLOTHY provenance hash mismatch')
    solver = json.loads(provenance)
    if solver['output']['sha256'] != record['upstream_sha256']:
        raise SystemExit('SLOTHY output mismatch')
    if solver['settings']['id'] != 'f1p5_r2_bottom':
        raise SystemExit('unexpected Pi 4 candidate')
    print(f"PASS: {count_files} assembly files and exact symbol-only Pi 4 import.")


if __name__ == '__main__':
    main()
