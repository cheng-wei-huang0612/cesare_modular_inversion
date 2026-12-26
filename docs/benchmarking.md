# Reproducing an inversion benchmark

Run the public commands directly on each target. They read no machine
inventory or remote configuration from the repository. A full run can
take over an hour on a small core when GMP is included.

| Command | Scope |
| --- | --- |
| `make bench-check` | Verify local functions against deterministic vectors without opening a PMU |
| `make bench-quick` | One short fixed-input smoke test of local assembly |
| `make bench` | Full local comparison on the current device |
| `make bench-all` | Full comparison including external implementations |
| `make bench-all QUICK=1 OFFLINE=1` | Short comparison using only cached or installed dependencies |
| `make bench FIELD=p25519 IMPL=turn_fold` | One selected implementation |
| `make bench ISOLATED=1` | Each entry in a separate executable with the empty call |
| `make report` | Regenerate the last successful local report, or the latest published snapshot on a fresh checkout |
| `make clean` | Remove build outputs, keeping dependency sources and their verified cache |
| `make clean-deps` | Explicitly remove the dependency sources and cached copies |

Use a quiet system, keep power and clock settings stable and check for
thermal or power throttling. Repeat any result that depends on a small
difference or unstable placement. Avoid simultaneous timing experiments
on a device. No target changes the governor, PMU permissions or system
configuration.

## Timing sources

**Linux AArch64.** The benchmark pins the process to the highest available
CPU, or to `PIN` when supplied. Use `PIN=3` on the tested four-core boards.
It opens a pinned, per-thread, user-space hardware cycle event through
`perf_event_open`. A failed, multiplexed or non-advancing counter stops
the run. The selected CPU must support the chosen compiler target.
The tested targets are `cortex-a72` and `cortex-a76`.

**Apple M4.** The runner requests user-interactive or background QoS and
reads `thread_selfcounts` per performance level. Use `CORE=P` or `CORE=E`
to select one cluster. Both run by default. An accepted batch must have
positive instructions and cycles on the requested cluster and no
counter advance on the other. Invalid batches are retried. Persistent
placement failures discard the repetition and trigger bounded retries.
This interface depends on macOS support and the M4 performance-level
ordering. There is no elapsed-time fallback.

## What is timed

Every implementation receives the same nonzero canonical value(s) and
writes a canonical inverse to a distinct buffer. Conversions required by
the adapter are timed. Allocation of the GMP modulus and scratch space,
input generation, validation and sorting are outside the timed region.

| Workload | Input | Interpretation |
| --- | --- | --- |
| `fixed` | One nontrivial canonical input | Warm, independent calls |
| `stream` | Same sequence of 1,000 seeded, distinct canonical inputs in each batch | Independent calls with changing data |
| `chain` | Previous result feeds the next call through alternating buffers | Dependent calls, alternating between a value and its inverse |
| `one`, `p-minus-one` | 1 and p−1 | Single-run controls |
| `width-max` | All input limbs set to their maximum | Additional local-only control outside the shared input domain |

Inversion is an involution on nonzero residues. The chain has a real
data dependency and only two mathematical values. Compare its results
separately from the stream. A fixed-input result alone says little about
variable-time code on general inputs.

The original p25519 fixed input is
`0x77665544332211000f1e2d3c4b5a6978fedcba98765432100123456789abcdef`.
The other fixed inputs use a deterministic draw from the upper half of
the field. [The generator](../scripts/benchmark.py) uses the digits of
the field name as a hexadecimal seed and Python modular inverses.
It builds 16,384 random inputs plus boundaries around powers of two and
their negatives, removes duplicates and checks output bytes, input
preservation and inversion twice for canonical values. Both link orders
pass validation before timing. The full external comparison checks
17,907 p25519, 18,681 p384 and 19,501 p521 vectors per entry and executable.
The local-only file adds the full-width control. Each CSV row includes
the SHA-256 of the exact input and reference-output file.

## Sampling and interpretation

Each full run warms every function for 20 batches. Each of 501 samples
rotates the order of all functions including an empty assembly call.
A batch contains 1,000 calls. Subtract the empty batch from the matching
sample **before** sorting and divide by 1,000. The sorted indices 50, 250
and 450 give P10, P50 and P90. Repeat each primary workload three times
in each of the forward and reverse object link orders. Controls run once
in forward order. Isolated executables have one order and three primary
runs. The quick profile uses 5 warmups, 51 samples, 100 calls and one
forward run.

The headline number is the median of the run medians. The range spans
their minimum and maximum. Relative spread is `100 × (max − min) / median`.
The P10 and P90 columns in the summary are medians of the corresponding
per-run quantiles. They are descriptive statistics, with no confidence
level implied. Treat overlap in the run ranges, a reversal between link
orders or a small gap on a noisy machine as grounds to repeat the test.
Check isolated runs before attributing a small difference to instructions.
No report selects a new default.

## External comparisons

[The dependency manifest](../bench/dependencies.json) pins public source
URLs, full revisions and SHA-256 digests of the inputs. A missing checkout
triggers a depth-one fetch of the pinned commit into
`bench-build/sources/<name>`. Only verified inputs are staged in
`bench-build/cache/`. Object files and executables live in
`bench-build/objects/` and `bench-build/binaries/`. Existing checkouts
elsewhere are left alone. `OFFLINE=1` disables all fetching.
A digest or correctness mismatch stops the comparison. Missing optional
tools, fetch failures or unavailable optional builds produce a skip and
an incomplete report. No command installs system packages.

| Entry | Fields | Timed operation |
| --- | --- | --- |
| s2n | All | Direct AArch64 `bignum_inv_<field>` from the pinned divsteps fork |
| nath | p25519 | lib25519 arm64-safegcdneon with its byte wrapper and preservation of D8–D15 |
| blst | p25519 | ARMv8 256-bit inverse plus both Montgomery corrections |
| libsodium | p25519 | Internal ref10 safegcd implementation with the 64-bit backend |
| crrl | p25519 | Rust w64 backend, field conversion, division and encoding |
| wolfssl | p25519 | ARMv8 `fe_invert` and canonical `fe_tobytes` |
| mpn_sec_invert | All | Mutable copy, fixed work budget of twice the storage width, and output copy |
| mpz_invert | All | Variable-time GMP import, inversion and export, excluded from constant-time comparisons |

Compile C adapters with `-O3 -DNDEBUG -mcpu=<cpu>` and the Rust object
with `-Copt-level=3 -Ctarget-cpu=<cpu>` using an installed Rust compiler.
The Rust adapter builds from a checked source subset without Cargo.
A trusted matching `CRRL_OBJECT` and numeric `RUST_VERSION` may be
supplied for a target without Rust. The default path builds locally.
GMP is system-provided through `pkg-config` or the compiler's normal
search paths and `-lgmp`. The optional adapters do not change the
production objects or require a network connection to use them.

## Results and publication

The runner replaces `build/benchmark.csv` only after success. It contains
per-run quantiles and the number of rejected batches for that executable
and repetition. That count is shared across its rows. Never sum it once
per implementation. The report writes `README.md`, `summary.csv` and
`runs.csv` under `build/report/`. Keep a copy of each device's completed
CSV before starting a new run.

```sh
make report INPUT='build/measurements/*.csv' OUTPUT=build/combined
make report COMPLETE=1 INPUT='build/full/*.csv' OUTPUT=build/review
make report COMPLETE=own INPUT='build/local/*.csv' OUTPUT=build/own-review
make check-public
```

Use separate directories for full, quick and isolated runs.
`COMPLETE=1` requires the full paired four-platform matrix, including
every external adapter. `COMPLETE=own` requires all local implementations
and their extra full-width control on every target. Both options regenerate
the input files and verify the vector digests. The report rejects duplicate repetitions,
mismatched inputs, mixed protocols, stale hashes, implausible quantiles
and missing orders. The CSV schema contains hardware family, core class,
numeric tool versions and algorithm identifiers. Keep private host
configuration, machine identifiers, raw logs and paths out of published
results. The working-tree scan checks archive contents too. Earlier Git
history is outside its scope.
