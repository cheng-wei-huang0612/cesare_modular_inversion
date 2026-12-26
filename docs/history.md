# Earlier p25519 measurements

The tables are snapshots of earlier experiments. Each comparison has its own link layout and set of implementations.

- [2026-12-26 comparison with six external implementations](2026-12-26.md)
- [2026-12-25 comparison before fvgs_innerloop](2026-12-25.md)

## Local cross-check on 2026-12-26

The five local implementations were also measured separately from the external libraries on the two Raspberry Pis. Values are the median of six paired run medians in cycles per inversion.

| Source suffix | Pi 400 | Pi 5 |
| --- | ---: | ---: |
| `176fb6f46201` | **3,357.927** | **2,530.694** |
| `d3cf4f1d5bee` | 4,267.066 | 2,668.411 |
| `f8a6dea8cb0e` | 3,917.271 | 3,295.906 |
| `043d7a693cb3` | 3,997.798 | 3,267.873 |
| `65a210bb6a4c` | 4,546.292 | 3,584.075 |

All five local implementations passed the full GMP suite on both Pis and
on the M4. The Pi 400 used the Pi 5's matching GMP header in a temporary
directory with its own installed library. The two shared libraries had
identical SHA-256 digests. Both Pis reported zero throttling flags.

## Pi 4 / Pi 5 performance (2026-09-14)

The three implementations in this table were compiled and tested natively on
**both hosts**. The later `turn_fold` candidate was absent from this run.
The table is **paired baseline-corrected CPU cycles per inversion**, summarized
as the median of six per-run medians. Each run measures 501 samples of 1,000 calls.
Three rounds use forward and reverse object link order.

| Source suffix | Pi 400 / A72, 1.8 GHz | Pi 5 / A76, 2.4 GHz |
| --- | ---: | ---: |
| `65a210bb6a4c` | 4546.236 | 3583.988 |
| `043d7a693cb3` | 3997.761 | 3274.993 |
| `f8a6dea8cb0e` | 3917.222 | 3303.463 |

On A72, the new `f8a6dea8cb0e` schedule reduces cycles by
**13.84% versus the earlier baseline** and
**2.01% versus the Pi 5 recommendation**.
On A76, `043d7a693cb3` remains fastest, reducing cycles by
**8.62% versus the baseline**.
The recommended variant ranked first in all six runs on its respective host.
Cycle ratios across different clock rates are not wall-time ratios.

Both machines used GCC 14.2.0-19, CPU 3, and the same source snapshots. Their
compiled implementation `.text` sections are identical. Governors remained
`ondemand`. No frequency limits were changed. Benchmark-before/after readings
were 1.8 GHz and 40.4–42.4 °C on Pi 400, and
2.4 GHz and 62.8–63.9 °C on Pi 5. All captured throttling flags were `0x0`.
The clocks were sampled at the start and end of the benchmark.

The paired runner warms every function, rotates function order each sample,
and subtracts the empty call from the same sample index before computing
percentiles. It rejects failed or multiplexed hardware counters. The primary
input is a fixed nonzero 255-bit value. Controls use 1 and `2^255-1`.
The separate correctness tests use random full-width inputs.

| Evidence | Pi 4 / Pi 400 | Pi 5 |
| --- | --- | --- |
| Median and range summary | [summary](../benchmarks/20260914/pi4/summary.json) | [summary](../benchmarks/20260914/pi5/summary.json) |
| Per-run results and telemetry | [results](../benchmarks/20260914/pi4/results.json) | [results](../benchmarks/20260914/pi5/results.json) |
| Commands | [commands](../benchmarks/20260914/pi4/commands.json) | [commands](../benchmarks/20260914/pi5/commands.json) |
| Full snapshots, binaries, raw batches | [pi4.zip](../benchmarks/20260914/pi4.zip) | [pi5.zip](../benchmarks/20260914/pi5.zip) |

The archives retain the measured sources, objects, test binaries and raw cycle arrays. Device identifiers were removed and temporary paths in metadata were normalized. The current verification command checks the new archive digests, recomputes paired statistics, verifies the original symbol substitution and compares the instruction hashes to the current sources.

## Historical Pi 5 measurements (2026-09-10)

Reference measurements on 2026-09-10 used GCC 14.2.0 with `-O3`, Linux
6.18.39+rpt-rpi-2712, and perf 6.18.39. Both sources were compiled on the Pi5.
The benchmark was pinned to CPU 3. CPU frequency was locked at each setting.

The following table records the actual 2026-09-10 measurements. Values are **baseline-corrected
cycles per call**, summarized as the median of five repetitions.

| Source suffix | Locked frequency | Repository framework | `perf stat` | Elapsed time × frequency |
|---|---:|---:|---:|---:|
| `65a210bb6a4c` | 2.4 GHz | 3584.15 | 3594.71 | 3596.50 |
| `043d7a693cb3` | 2.4 GHz | 3279.80 | 3279.70 | 3281.26 |
| `65a210bb6a4c` | 1.5 GHz | 3584.82 | 3594.90 | 3597.88 |
| `043d7a693cb3` | 1.5 GHz | 3267.41 | 3279.55 | 3282.23 |
