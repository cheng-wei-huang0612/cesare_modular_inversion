"""Negative tests for the target identity gate. No files are changed."""
from contextlib import redirect_stdout
from io import StringIO
import struct
import unittest
from unittest.mock import patch

import check_target as target


class TargetTests(unittest.TestCase):
    def test_original(self):
        with redirect_stdout(StringIO()):
            target.check()

    def test_source_changed(self):
        with patch.object(target, "ASM") as path:
            path.read_bytes.return_value = b"ret\n"
            with self.assertRaisesRegex(ValueError, "Assembly digest"):
                target.check()

    def test_code_word_changed(self):
        elf = target.ELF.read_bytes()
        start = elf.index(target.text_section(elf))
        i = start + (813 - 1) * 4
        with patch.object(target, "ELF") as path:
            path.read_bytes.return_value = elf[:i] + bytes([elf[i] ^ 1]) + elf[i+1:]
            with self.assertRaisesRegex(ValueError, "Text digest"):
                target.check()

    def test_symbol_renamed(self):
        elf = target.ELF.read_bytes().replace(b"lab_turn_fold", b"lab_turn_f0ld")
        with self.assertRaisesRegex(ValueError, "symbol"):
            target.text_section(elf)

    def test_machine_changed(self):
        elf = bytearray(target.ELF.read_bytes())
        struct.pack_into("<H", elf, 18, 62)
        with self.assertRaisesRegex(ValueError, "AArch64"):
            target.text_section(elf)

    def test_opcode_list_changed(self):
        path = target.ROOT / "model/opcodes.ml"
        words = path.read_text().replace("0xd65f03c0", "0xd503201f")
        with patch.object(type(path), "read_text", return_value=words):
            with self.assertRaisesRegex(ValueError, "opcode list"):
                target.check()


if __name__ == "__main__":
    unittest.main()
