# Cesare modular inversion

Standalone little-endian AArch64 assembly for inversion modulo three primes.
Each implementation is a single preprocessed `.S` file. Choose one per field
and link the object directly. The assembly has no runtime dependencies.

| Field | Prime | Unsigned input and output | C symbol | Variants |
| --- | --- | --- | --- | ---: |
| [p25519](fields/p25519.json) | 2²⁵⁵ − 19 | 4 × 64 bits | `invert_p25519` | 5 |
| [p384](fields/p384.json) | 2³⁸⁴ − 2¹²⁸ − 2⁹⁶ + 2³² − 1 | 6 × 64 bits | `invert_p384` | 1 |
| [p521](fields/p521.json) | 2⁵²¹ − 1 | 9 × 64 bits | `invert_p521` | 1 |

## Measurements on 2026-12-28

Net PMU cycles per inversion using one fixed, nonzero input. Each number
is the median of six paired run medians. Lower is better. The Cortex-A72
board is a Raspberry Pi 400. The Cortex-A76 board is a Raspberry Pi 5.

| Field | Local implementation | Pi 400 | Pi 5 | M4 P | M4 E |
| --- | --- | ---: | ---: | ---: | ---: |
| p25519 | default_alt `65a210bb6a4c` | 4,546.49 | 3,584.80 | 3,414.71 | 3,626.32 |
| p25519 | x24_ff `043d7a693cb3` | 3,997.98 | 3,272.80 | 2,730.10 | 3,058.25 |
| p25519 | x24_a72 `f8a6dea8cb0e` | 3,917.51 | 3,308.12 | 2,712.93 | 3,035.02 |
| p25519 | turn_fold `d3cf4f1d5bee` | 4,267.41 | 2,671.48 | 2,358.46 | 2,614.26 |
| p25519 | fvgs_innerloop `176fb6f46201` | **3,358.30** | **2,532.39** | **2,058.19** | **2,479.17** |
| p384 | x30 `b540194bbd52` | **5,214.80** | **3,805.48** | **3,135.65** | **3,742.21** |
| p521 | x30 `1676c08cbb0a` | **8,051.13** | **5,141.39** | **4,265.90** | **5,058.40** |

The [comparison tables](results/2026-12-28/README.md) cover all 31 entries,
including five FastP implementations for each of p384 and p521.
FastP NEON was the fastest external entry on both boards for those fields,
and FastP Go ARM64 was fastest on both M4 core types, excluding variable-time
GMP. The [measurement notes](results/README.md) cover variation by link
order and earlier comparisons.

## Use one implementation

```sh
cc -c asm/aarch64/p25519/invert_p25519_043d7a693cb3.S -o invert_p25519.o
cc -Iinclude caller.c invert_p25519.o -o caller
```

```c
#include "invert.h"

void example(uint64_t x[4])
{
    invert_p25519(x, x);
}
```

The [C and C++ header](include/invert.h) declares all entry points.
Limb zero is least significant. The routine accepts the entire input width,
including all 576 bits for p521. It returns the unique inverse in `[0,p)`
or zero for any multiple of the modulus. Use disjoint buffers or the
same buffer. Other overlaps are outside the shared contract.

## Build and check

Use Python 3.9 or later, Make and a native AArch64 C compiler on Linux or
macOS. A normal checkout is sufficient. The historical submodule is optional.

```sh
make list
make
make FIELD=p25519 CPU=cortex-a72
make FIELD=p25519 IMPL=fvgs_innerloop
make verify
make test
make bench-quick
make bench
make bench-all
```

`make` writes `build/invert_<field>.o` for each selected field.
`make test` and the benchmark targets exercise **all** implementations in
scope unless narrowed with `FIELD` or `IMPL`. GMP development files are
required for `make test`. The local assembly benchmarks need only the
compiler, Python and access to hardware cycle counters.

| Selection | p25519 | p384 | p521 |
| --- | --- | --- | --- |
| Generic, Cortex-A76 | `043d7a693cb3` | `b540194bbd52` | `1676c08cbb0a` |
| Cortex-A72 | `f8a6dea8cb0e` | `b540194bbd52` | `1676c08cbb0a` |

Defaults are explicit in the field manifests. Measurements never change
them automatically. See [the integration guide](docs/implementations.md)
for the ABI, names and process for adding an implementation.

## Benchmarking

All public targets run on the current device. `make bench` measures
fixed-input throughput, a stream of distinct inputs and dependent
inversions. `make bench-all` adds pinned external comparisons, including
five FastP entries each for p384 and p521. It fetches only the listed
files from each project into the ignored `bench-build/` directory.
FastP uses 14 files from note 000002, shared by both fields. Use
`OFFLINE=1` to forbid downloads. Skipped comparisons are identified in
the report. No target installs a compiler, GMP or other system tools.

Read [the protocol](docs/benchmarking.md) for PMU requirements,
comparison boundaries and report generation. The [earlier p25519
measurements](docs/history.md) include the original paired evidence.

## Verification

`make verify` checks source digests, instruction bytes, the original
measurements and the proof target. `make proof` runs a full Docker replay
of [the turn_fold HOL Light proof](verification/hol-light/p25519/turn_fold/README.md)
for p25519 `d3cf4f1d5bee`. Its claims apply to those instruction bytes
and the documented ARM model. The other six implementations have no
formal proof in this repository.

`make valgrind` and `make welch` run independent implementation checks.
See [testing and verification](docs/verification.md) for interpretation
and limitations.

## License

Original project work is available under the [MIT License](LICENSE).
[Third-party notices](THIRD_PARTY.md) describe the separate dependencies
and the origin of the proof model.
