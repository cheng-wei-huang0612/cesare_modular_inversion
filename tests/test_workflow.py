"""Offline checks of selection, comparison integrity and privacy controls."""
import gzip
import io
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch
import zipfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import benchmark
import check_public
import dependencies
import fields
import report


class Workflow(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.tmp = Path(tmp.name)

    def test_defaults(self):
        specs = fields.load_fields()
        self.assertEqual(specs["p25519"]["defaults"]["cortex-a72"], "f8a6dea8cb0e")
        self.assertEqual(specs["p25519"]["defaults"]["cortex-a76"], "043d7a693cb3")
        self.assertEqual(specs["p384"]["limbs"], 6)
        self.assertEqual(specs["p521"]["limbs"], 9)
        self.assertEqual(fields.selected("p25519", "turn_fold")[0][1][0]["id"], "d3cf4f1d5bee")
        with self.assertRaises(SystemExit):
            fields.selected("p521", "turn_fold")

    def test_moduli(self):
        specs = fields.load_fields()
        values = {"p25519": 2**255-19, "p384": 2**384-2**128-2**96+2**32-1, "p521": 2**521-1}
        for name, value in values.items():
            self.assertEqual(int(specs[name]["modulus"], 16), value)

    def test_published_summaries(self):
        for path in (fields.ROOT / "results").rglob("runs.csv"):
            folder = path.parent
            with self.subTest(snapshot=folder.name):
                rows, skipped = report.read_runs([path])
                self.assertFalse(skipped)
                summary = list(report.summarize(rows))
                generated = self.tmp / "summary.csv"
                report.save(generated, report.SUMMARY, summary)
                self.assertEqual(generated.read_bytes(), (folder / "summary.csv").read_bytes())
                self.assertEqual(report.markdown(summary, skipped), (folder / "README.md").read_text())

    def test_vector_domains(self):
        for name, spec in fields.load_fields().items():
            p = int(spec["modulus"], 16)
            width = spec["limbs"]*8
            file = self.tmp / name
            count = benchmark.cases(spec, file, quick=True)
            data = file.read_bytes()
            self.assertEqual(len(data), count*width*2)
            self.assertEqual(benchmark.cases(spec, file, quick=True, own=True), count+1)
            full = file.read_bytes()
            self.assertEqual(data, full[:-2*width])
            self.assertEqual(full[-2*width:-width], bytes([255])*width)
            for i in range(0, len(full), 2*width):
                x = int.from_bytes(full[i:i+width], "little")
                y = int.from_bytes(full[i+width:i+2*width], "little")
                self.assertTrue(0 < y < p and x*y % p == 1)
                self.assertTrue(i >= len(data) or 0 < x < p)
            if name == "p25519":
                self.assertEqual(int.from_bytes(full[:width], "little"), benchmark.MAIN)

    def test_offline_missing(self):
        with patch.object(dependencies, "CACHE", self.tmp), patch.dict(os.environ, OFFLINE="1"), \
             patch.object(dependencies, "run") as command:
            with self.assertRaises(FileNotFoundError):
                dependencies.fetch("s2n")
            command.assert_not_called()

    def test_corrupt_cache(self):
        src = self.tmp / "sources/s2n"
        f = src / next(iter(dependencies.DEPS["s2n"]["files"]))
        f.parent.mkdir(parents=True)
        f.write_bytes(b"changed")
        with patch.object(dependencies, "CACHE", self.tmp), self.assertRaisesRegex(ValueError, "checksum"):
            dependencies.fetch("s2n")

    def test_fastp_downloads_only_pinned_files(self):
        pinned = dependencies.DEPS["fastp"]
        paths = list(pinned["files"])
        self.assertTrue(paths)
        self.assertTrue(all(p.startswith("notes/000002-fast-p521-p384/") for p in paths))
        data = b"verified source"
        dep = dict(pinned, files={p: fields.sha(data) for p in paths})
        urls = []

        def serve(request, timeout):
            urls.append(request.full_url)
            response = io.BytesIO(gzip.compress(data))
            response.headers = {"Content-Encoding": "gzip"}
            return response

        with patch.object(dependencies, "CACHE", self.tmp), \
             patch.dict(dependencies.DEPS, fastp=dep), \
             patch.dict(os.environ, OFFLINE="0", FASTP_SRC=""), \
             patch("urllib.request.urlopen", side_effect=serve), \
             patch.object(dependencies, "run") as command:
            root = dependencies.fetch("fastp")
            for p in paths:
                self.assertEqual((root / p).read_bytes(), data)
            base = "https://raw.githubusercontent.com/anthropics/crypto-notes/"+dep["revision"]+"/"
            self.assertEqual(urls, [base+p for p in paths])
            (self.tmp / "sources/fastp" / paths[0]).unlink()
            dependencies.fetch("fastp")
            self.assertEqual(urls[-1], base+paths[0])
            with patch.dict(os.environ, OFFLINE="1"):
                dependencies.fetch("fastp")
            self.assertEqual(len(urls), len(paths)+1)
            command.assert_not_called()

    def test_fastp_bad_fetch_never_enters_cache(self):
        with patch.object(dependencies, "CACHE", self.tmp), \
             patch.dict(os.environ, OFFLINE="0", FASTP_SRC=""), \
             patch.object(dependencies, "download", return_value=b"changed"), \
             self.assertRaisesRegex(ValueError, "checksum"):
            dependencies.fetch("fastp")
        self.assertFalse((self.tmp / "sources/fastp").exists())

    def test_fastp_local_source_offline(self):
        rel = next(iter(dependencies.DEPS["fastp"]["files"]))
        src = self.tmp / "checkout" / rel
        src.parent.mkdir(parents=True)
        src.write_bytes(b"local")
        dep = dict(dependencies.DEPS["fastp"], files={rel: fields.sha(b"local")})
        with patch.object(dependencies, "CACHE", self.tmp), \
             patch.dict(dependencies.DEPS, fastp=dep), \
             patch.dict(os.environ, OFFLINE="1", FASTP_SRC=str(self.tmp / "checkout")), \
             patch.object(dependencies, "download") as download:
            self.assertEqual((dependencies.fetch("fastp") / rel).read_bytes(), b"local")
            download.assert_not_called()

    def test_archive_scan(self):
        buf = io.BytesIO()
        with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED) as z:
            z.writestr("data", b'{"node":' + b'"example"}')
        self.assertIn("device metadata", check_public.issues(buf.getvalue()))
        self.assertFalse(check_public.issues(b"Raspberry Pi 400, Cortex-A72, 1.8 GHz"))

    def test_mac_retry(self):
        reject = subprocess.CompletedProcess([], 1, "", "Could not collect a batch on the requested core type\n")
        accept = subprocess.CompletedProcess([], 0, "ok\n", "")
        with patch("builtins.print"), patch.object(benchmark, "MAC", True), patch.object(benchmark.time, "sleep"), \
             patch.object(subprocess, "run", side_effect=[reject, accept]):
            self.assertEqual(benchmark.measure("x", "y", "P", "fixed", 51, 5), ["ok"])

    def test_pmu_failure_stops(self):
        reject = subprocess.CompletedProcess([], 1, "", "non-advancing counter")
        with patch.object(subprocess, "run", return_value=reject) as call:
            with self.assertRaisesRegex(SystemExit, "non-advancing"):
                benchmark.measure("x", "y", "linux", "fixed", 51, 5)
            call.assert_called_once()

    def sample(self):
        v = fields.load_fields()["p25519"]["implementations"][0]
        return dict(cpu="cortex-a72", core="linux", field="p25519", implementation=v["id"],
                    profile="quick", layout="paired", order="forward", workload="fixed",
                    round="1", warmup="5", samples="51", batch="100", rejected="0",
                    p10="90.000000", median="100.000000", p90="115.000000",
                    origin=v["text_sha256"], vectors="0"*64, compiler="14.2.0",
                    gmp="-", rust="-", go="-", status="ok")

    def read(self, *rows, complete=False):
        path = self.tmp / "data.csv"
        report.save(path, benchmark.COLUMNS, rows)
        return report.read_runs([path], complete)

    def test_report_rejects_incomplete_or_mixed(self):
        row = self.sample()
        self.assertEqual(len(self.read(row)[0]), 1)
        with self.assertRaisesRegex(ValueError, "Incomplete"):
            self.read(row, complete=True)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            self.read(row, row)
        for change in (dict(profile="full", warmup="20", samples="501", batch="1000"),
                       dict(p90="1.000000"), dict(origin="0"*64), dict(cpu="unverified"),
                       dict(compiler="unexpected"), dict(workload="chain"), dict(round="2")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                self.read(dict(row, **change))

    def test_report_marks_skips(self):
        row = self.sample()
        rows, skips = self.read(row, dict(row, status="skip", implementation="crrl"))
        self.assertIn("Incomplete", report.markdown(list(report.summarize(rows)), skips))

    def test_fastp_matrix(self):
        specs = fields.load_fields()
        names = {"fastp_neon", "fastp_go_arm64", "fastp_c", "fastp_rust", "fastp_go"}
        self.assertFalse(names & report.required(specs["p25519"]))
        origin = dependencies.DEPS["fastp"]["revision"]
        data = []
        for f in ("p384", "p521"):
            self.assertTrue(names <= report.required(specs[f]))
            self.assertNotIn("fastp", report.required(specs[f]))
            data.extend(dict(self.sample(), field=f, implementation=n, origin=origin, go="1.24.4")
                        for n in names)
        rows, skipped = self.read(*data)
        table = report.markdown(list(report.summarize(rows)), skipped)
        for n in names:
            self.assertEqual(table.count("| "+n+" |"), 2)
        with self.assertRaisesRegex(ValueError, "Toolchain"):
            self.read(*data[:-1], dict(data[-1], go="1.23.0"))
        with self.assertRaisesRegex(ValueError, "revision"):
            self.read(dict(data[0], origin="0"*40))
        with self.assertRaisesRegex(ValueError, "Unknown implementation"):
            self.read(dict(data[0], field="p25519"))

    def test_variable_time_excluded(self):
        r = self.sample()
        r.update(min="98", max="102")
        table = report.comparisons([r, dict(r, implementation="mpz_invert", median="50"),
                                    dict(r, implementation="s2n", median="125", min="120", max="130")])
        self.assertIn("| s2n | +20.00% | no |", "\n".join(table))

    def test_report_median_of_six(self):
        row = dict(self.sample(), profile="full", warmup="20", samples="501", batch="1000")
        runs = [dict(row, workload=w, round=i, order=o)
                for w, i, o in report.expected_runs("full", "paired", own=True)]
        for r, mid in zip([r for r in runs if r["workload"] == "fixed"], (98, 104, 101, 99, 110, 100)):
            r["median"] = f"{mid:.6f}"
        rows, _ = self.read(*runs)
        s = next(t for t in report.summarize(rows) if t["workload"] == "fixed")
        self.assertEqual(s["median"], "100.500000")
        self.assertEqual(s["runs"], 6)
        with self.assertRaisesRegex(ValueError, "Missing rounds"):
            self.read(*runs[:-1])


if __name__ == "__main__":
    unittest.main()
