"""Check the complete AArch64 ELF symbol against the assembly and HOL words."""

import argparse
import hashlib
from pathlib import Path
import re
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ASM = ROOT / "asm/turn_fold.opt.d3cf4f1d5bee67d0.S"
ELF = ROOT / "asm/turn_fold.elf"
SRC_HASH = "d3cf4f1d5bee67d0eb24517a0fa4d4a3ca4ca8e265913a84653197442e1c8a32"
TEXT_HASH = "54e72e2d29daec21ccfb54ba06cbd5dde9b3d3fc7bdd4f888452ad9f1fd06db6"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def text_section(blob):
    require(blob[:6] == b"\x7fELF\x02\x01" and
            struct.unpack_from("<HH", blob, 16) == (1, 183), "Expected AArch64 REL ELF64 LE")
    offset, = struct.unpack_from("<Q", blob, 40)
    size, count, names = struct.unpack_from("<HHH", blob, 58)
    require(size == 64 and 0 < names < count, "ELF section headers")
    sections = [struct.unpack_from("<IIQQQQIIQQ", blob, offset + i * size)
                for i in range(count)]

    def contents(i):
        start, length = sections[i][4:6]
        require(start + length <= len(blob), "Truncated section")
        return blob[start:start + length]

    def string(i, start):
        data = contents(i)
        return data[start:data.index(b"\0", start)]

    text, = [i for i, s in enumerate(sections) if string(names, s[0]) == b".text"]
    require(sections[text][1] == 1 and sections[text][2] & 4, "Non-executable text")
    require(not any(s[1] in (4, 9) and s[7] == text for s in sections), "Text relocations")
    table, = [i for i, s in enumerate(sections) if s[1] == 2]
    symbols = [entry for entry in struct.iter_unpack("<IBBHQQ", contents(table))
               if string(sections[table][6], entry[0]) == b"lab_turn_fold"]
    require(len(symbols) == 1 and symbols[0][1:] == (18, 0, text, 0, 4616),
            "Unexpected lab_turn_fold symbol, binding or size")
    return contents(text)


def check(reassemble=False):
    require(hashlib.sha256(ASM.read_bytes()).hexdigest() == SRC_HASH, "Assembly digest")
    code = text_section(ELF.read_bytes())
    require(len(code) == 4616 and hashlib.sha256(code).hexdigest() == TEXT_HASH, "Text digest")
    literals = (ROOT / "model/opcodes.ml").read_text()
    words = [int(w, 16) for w in re.findall(r"0x[0-9a-f]{8}", literals)]
    require(struct.pack("<1154I", *words) == code, "HOL opcode list")
    anchors = {
        1: 0xa941402a, 2: 0xa9403022, 190: 0xd28002c3, 488: 0xd503201f,
        489: 0x6ea0ba52, 490: 0x4f265653, 491: 0xd1000463, 813: 0xb5ffd783,
        814: 0x6ea0ba52, 815: 0x4f265653,
        1152: 0xa9000c08, 1153: 0xa901140c, 1154: 0xd65f03c0,
    }
    for index, expected in anchors.items():
        require(words[index - 1] == expected, f"Incorrect word at instruction {index}")
    displacement = ((words[812] >> 5 & 0x7ffff) ^ 0x40000) - 0x40000
    require(813 + displacement == 489, "Loop branch target")
    if reassemble:
        with tempfile.TemporaryDirectory() as tmp:
            fresh = Path(tmp) / "fresh.elf"
            subprocess.run(["clang", "--target=aarch64-linux-gnu", "-c", ASM, "-o", fresh],
                           check=True)
            require(text_section(fresh.read_bytes()) == code, "Fresh assembly differs")
    print("TURN_FOLD_TARGET_OK 1154 opcodes 4616 bytes", TEXT_HASH, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reassemble", action="store_true")
    check(parser.parse_args().reassemble)
