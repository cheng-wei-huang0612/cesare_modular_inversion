# Hardware measurements

## 2026-12-27 (UTC+8)

- [Full comparison](2026-12-27/README.md) with all adapters and 1,680 per-run summaries
- [Assembly-only cross-check](2026-12-27/own/README.md) with 588 per-run summaries and an extra full-width control
- [Measurement protocol](../docs/benchmarking.md) and [source revisions](../bench/dependencies.json)
- [Previous p25519 comparisons](../docs/history.md)

The full comparison covered 13 implementations for p25519 and four each
for p384 and p521. All entries passed the reference vectors in both link
orders. All three primary workloads had six run medians per entry and
target. The two shared controls each had one forward run.

The p25519 `fvgs_innerloop` implementation recorded the lowest local
median on all four targets for fixed, stream and chain. With
variable-time `mpz_invert` separated, s2n was the fastest external entry
for every primary workload and field. Against s2n on the fixed input,
the lowest local median used 24.26–51.27% fewer cycles for p25519,
29.90–60.97% fewer for p384 and 34.41–69.29% fewer for p521.
These ranges compare like workloads within each target. Defaults remain
a separate review decision.

### Environment

| Target | Operating system | Compiler | Rust | PMU |
| --- | --- | --- | --- | --- |
| Raspberry Pi 400 Rev 1.0, Cortex-A72 | Linux 6.18.34+rpt-rpi-v8 | GCC 14.2.0 | 1.98.1 | CPU 3, user cycles |
| Raspberry Pi 5 Model B Rev 1.0, Cortex-A76 | Linux 6.18.39+rpt-rpi-2712 | GCC 14.2.0 | 1.98.1 | CPU 3, user cycles |
| Apple M4 P and E | macOS 27.0.1 | Apple Clang 21.0.0 | 1.99.1 | Per-thread cycles by performance level |

All devices used GMP 6.3.0. The Pi 400 used a temporary development
header matching its installed runtime after both Linux shared libraries
were checked for byte equality. Its CRRL object was compiled on the
Cortex-A76 system with `-Ctarget-cpu=cortex-a72`. All other compilation
and every timed call ran on the target device.

Both Raspberry Pis reported zero throttling flags at the beginning,
during a spot check and at the end of the full comparison. The sampled
clocks were 1.8 GHz on the Pi 400 with the ondemand governor and
2.4 GHz on the Pi 5 with the performance governor. No frequency or
power settings were changed.

The M4 rejected 458 P-core and 2 E-core batch attempts in the full
comparison. Each target supplied 250,080 accepted batches including
warmups and empty calls. Separate short development checks overlapped
part of the M4 comparison. An isolated P-core smoke test exhausted its
placement retries during this period and passed after the comparison
finished. The independent assembly-only run provides a check of the
local medians in a different link layout.

### Variation

Across the seven local implementations and four targets, the largest
absolute change in a fixed-input median between the two builds was
0.41% of the full comparison value. The corresponding maxima were 1.03%
for streaming inputs and 0.53% for dependent calls. The assembly-only
run also put `fvgs_innerloop` first for every primary p25519 workload
and target.

The largest relative range among local primary measurements was 4.28%
for the p384 stream on the Cortex-A76. The six medians ran from 3,580.93
to 3,736.06 cycles, with higher values in reverse link order. The separate
assembly-only run ranged from 3,600.59 to 3,617.93. The full table keeps
all six observations. Small differences on this workload warrant another
measurement. Inspect [all ranges](2026-12-27/summary.csv) and the
[per-run quantiles](2026-12-27/runs.csv) before drawing conclusions.

### Validation

All seven implementations passed one million deterministic random inputs
each plus fixed cases, ABI, in-place and guard-page checks on each of the
three physical devices. All seven passed Memcheck on the Pi 5. Valgrind
was unavailable on the other devices.

The [Welch procedure](../docs/verification.md) ran an identical-input
control and a fixed-versus-random screen for every implementation.
The table gives the largest absolute statistic over the seven entries
and three checkpoints. Both corrected runs are included for the Pi 5.

| Target | Control | Screen |
| --- | ---: | ---: |
| Cortex-A72 | 2.243 | 2.437 |
| Cortex-A76, first run | 1.334 | 2.440 |
| Cortex-A76, repeat | 1.975 | 2.200 |
| M4 P | 1.667 | 1.773 |
| M4 E | 1.898 | 1.897 |

No corrected screen reached 4.5. The original in-loop selection method
also flagged identical inputs and was discarded. These screens have
finite sensitivity. Only p25519 `d3cf4f1d5bee` has a
[replayed HOL Light proof](../verification/hol-light/p25519/turn_fold/AUDIT.md).
The proof concerns the specified ARM model.
