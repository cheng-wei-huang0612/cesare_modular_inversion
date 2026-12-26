# Testing and verification

## Functional tests

```sh
make test
make test FIELD=p521 TESTS=10000 SEED=0x25519
make test FIELD=p25519 IMPL=turn_fold CASE=0x1234
make bench-check
```

The default native test requires GMP development headers and a 64-bit
GMP library. It runs a million deterministic full-width SplitMix64 inputs
per implementation and fixed cases. Set `CASE` to an unsigned decimal or
`0x`-prefixed integer for a single-case replay. Out-of-range cases fail.

The test checks reduction, `mpz_invert`, the product identity, a canonical
result, preservation of the input, exact in-place calls and callee-saved
registers. It independently checks Fermat inversion on fixed inputs and
the first 1,024 random cases. Boundaries include adjacent values around
powers of two, multiples of the modulus, the largest representable
multiple, and sign-extended integer patterns from −4,000 to 4,000.
Two placements against inaccessible guard pages check both edges of the
input and output buffers. The ABI probe checks SP, X19–X29 and D8–D15.
Guard pages are exercised by a normal suite run, outside single-case replay.

`make bench-check` runs the independent Python reference vectors against
the renamed local objects in the benchmark executables. It needs neither
GMP nor PMU access. The [Python algorithm references](../alg/) remain
available for p25519.

## Implementation checks

```sh
make valgrind
make welch
make check-ct
```

The Memcheck driver on Linux AArch64 marks synthetic input bytes
undefined and exercises both disjoint and in-place calls. Memcheck errors
fail the target. A missing executable or header produces a visible skip.

The timing driver runs two processes per implementation and core. The
control assigns the value one to both labels. The screen compares one
with nonzero pseudorandom inputs strictly below the top field bit.
Each process prepares all inputs and the randomized order of each
balanced pair before opening the PMU. The collector uses the same aligned
buffers and call site throughout. It records samples without reading
labels. Welford updates accumulate the means and sample variances only
after collection.

Each process discards 1,000 warmups and collects 100,000 accepted
single-call cycle counts. The checkpoints are 10,000, 50,000 and 100,000.
The reported delta is mean cycles for label zero minus mean cycles for
label one. An absolute Welch statistic of at least 4.5 at any checkpoint
requests review. A signal in the identical-input control, zero variance,
core placement failure or counter failure makes the result inconclusive.
Review and inconclusive results return a nonzero status. Avoid concurrent
measurement and repeat on a quiet target before interpreting a signal.

During development on Cortex-A76, selecting inputs and updating statistics
between timed calls flagged four p25519 variants even with identical
inputs under both labels. That control invalidated the initial inference.
Separating preparation, collection and analysis removed the effect in the
follow-up run without changing the implementation bytes or threshold.

These checks exercise specific inputs and a particular environment.
They cannot certify physical constant-time behavior.

## Code identity and proof

`make verify` compares every source and instruction digest to its manifest,
including builds with a renamed benchmark symbol. It verifies the
September 2026 paired evidence, checks the archived symbol-only A72
import and runs the Python rejection tests. The local proof checker
compares the source, ELF function, 1,154 literal opcodes and live
`turn_fold` code. An AArch64 assembler is needed for the live objects.
An x86 host can use Clang targeting AArch64 ELF for these checks.

`make proof` additionally replays the HOL Light development in a fresh
Docker container. See the [environment](../verification/hol-light/p25519/turn_fold/ENVIRONMENT.md),
[theorems](../verification/hol-light/p25519/turn_fold/README.md) and
[audit](../verification/hol-light/p25519/turn_fold/AUDIT.md).
Only the p25519 implementation with ID `d3cf4f1d5bee` is covered.
Functional correctness, the memory-access bounds and equality of modeled
event traces depend on the documented machine model and preconditions.
No conclusion transfers automatically to a different schedule.
