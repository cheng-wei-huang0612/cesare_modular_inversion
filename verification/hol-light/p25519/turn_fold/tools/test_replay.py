"""Exercise rejection paths in the transcript checker without running HOL."""
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from unittest import TestCase, main
from unittest.mock import patch

import replay


class ReplayTests(TestCase):
    def run_transcript(self, lines, status=0, stage="replay"):
        with patch.object(replay.subprocess, "Popen") as popen, \
                redirect_stdout(StringIO()), redirect_stderr(StringIO()):
            process = popen.return_value.__enter__.return_value
            process.stdout = iter(lines)
            process.wait.return_value = status
            replay.run(stage)

    def transcript(self, stage="replay"):
        return [f"TF_CLOSED {name}" for name in sorted(replay.REQUIRED[stage])] + [
            f"TF_REPLAY_PASS {stage} axioms=3 added=0"
        ]

    def test_commands(self):
        for stage in replay.STAGES:
            with self.subTest(stage=stage):
                self.run_transcript(self.transcript(stage), stage=stage)
                script = replay.script(stage)
                self.assertIn("use_file_raise_failure := true", script)
                self.assertIn("axioms()", script)

    def test_nonzero_process_exit(self):
        with self.assertRaises(SystemExit):
            self.run_transcript(self.transcript(), status=1)

    def test_error_followed_by_success(self):
        for line in ("Exception: Failure", "Error in included file foo.ml",
                     "\x1b[31mError\x1b[0m: Unbound value", "TF_UNDECODED 00000000"):
            with self.subTest(line=line), self.assertRaises(SystemExit):
                self.run_transcript([line] + self.transcript())

    def test_no_pass_or_duplicate_pass(self):
        lines = self.transcript()
        for tail in ([], [lines[-1], lines[-1]]):
            with self.subTest(tail=tail), self.assertRaises(SystemExit):
                self.run_transcript(lines[:-1] + tail)

    def test_missing_conclusion(self):
        for name in replay.FUNCTIONAL_RESULTS | replay.SAFETY_RESULTS:
            with self.subTest(name=name), self.assertRaises(SystemExit):
                self.run_transcript([line for line in self.transcript()
                                     if line != f"TF_CLOSED {name}"])

    def test_smaller_target_cannot_pass_full_replay(self):
        with self.assertRaises(SystemExit):
            self.run_transcript(self.transcript("functional"))

    def test_axiom_count_changed(self):
        lines = self.transcript()
        lines[-1] = "TF_REPLAY_PASS replay axioms=4 added=1"
        with self.assertRaises(SystemExit):
            self.run_transcript(lines)


if __name__ == "__main__":
    main()
