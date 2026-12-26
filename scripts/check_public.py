"""Scan publishable working files and embedded archives without printing matches."""
import io
import re
import subprocess
import sys
import zipfile
from pathlib import Path

from fields import ROOT

RULES = {
    "device identifier": rb'(?i)\bserial(?:\s+number)?\s*[:=]\s*[0-9a-f]{6,}',
    "device metadata": rb'(?i)"(?:node|hostname|host_name|ssh_host|ssh_alias|serial|ip_address|username)"\s*:\s*"[^"]+"',
    "local home": rb'/(?:Users|home)/(?!opam/)[a-zA-Z0-9._-]+/',
    "local network name": rb'(?i)\b[a-z0-9_-]+\.local(?:domain)?\b',
    "private network": rb'(?<![\d.])(?:(?:10|127)\.\d{1,3}|192\.168|172\.(?:1[6-9]|2\d|3[01]))\.\d{1,3}\.\d{1,3}(?![\d.])',
    "network interface": rb'(?i)(?:[0-9a-f]{2}:){5}[0-9a-f]{2}',
    "remote destination": rb'(?i)(?:^|\s)(?:ssh|scp|rsync)\s+(?:-\S+\s+)*[a-z0-9_.@-]+',
    "remote login": rb'(?i)\b[\w.-]+@[\w.-]+:[/~]',
    "key material": rb'-----BEGIN (?:[A-Z]+ )?PRIVATE KEY-----',
}


def issues(data, depth=0):
    found = {kind for kind, pat in RULES.items() if re.search(pat, data, re.M)}
    if data.startswith(b"PK\x03\x04"):
        if depth >= 3:
            return found | {"nested archive depth"}
        with zipfile.ZipFile(io.BytesIO(data)) as z:
            found.update(issues(z.comment, depth+1))
            for item in z.infolist():
                if item.file_size > 64 * 1024 * 1024:
                    found.add("oversize archive member")
                    continue
                found.update(issues(item.filename.encode()+b"\0"+item.comment, depth+1))
                found.update(issues(z.read(item), depth+1))
    return found


def main():
    paths = subprocess.check_output(["git", "ls-files", "--cached", "--others",
                                     "--exclude-standard", "-z"], cwd=ROOT).split(b"\0")
    errors = count = 0
    for raw in paths:
        if not raw:
            continue
        path = ROOT / Path(raw.decode())
        if path.is_symlink():
            raise SystemExit("Review symbolic link in publishable files")
        if not path.is_file():
            continue
        count += 1
        found = issues(path.read_bytes()) | issues(raw)
        if found:
            errors += 1
            label = "<redacted path>" if issues(raw) else path.relative_to(ROOT)
            print(label, ", ".join(sorted(found)), file=sys.stderr)
    if errors:
        raise SystemExit(f"Review {errors} file(s) for private data")
    print(f"PASS public data checks on {count} working files including ZIP contents")


if __name__ == "__main__":
    main()
