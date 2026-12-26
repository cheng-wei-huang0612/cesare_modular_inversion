# HOL Light verification of the turn_fold P25519 inverter

This directory verifies the AArch64 function `lab_turn_fold` in
[the fixed assembly](asm/turn_fold.opt.d3cf4f1d5bee67d0.S). It contains the
assembly, the [relocatable ELF](asm/turn_fold.elf), the complete instruction
list, the local ARM model extensions, the proofs and the replay driver.
Copy the directory as a unit. It needs no sibling source tree.

## What the theorems say

Let `p = 2^255 - 19`. At entry, X0 points to four output words, X1 points
to four input words and X30 holds the return address. Let `n` be the
unsigned little-endian input. The [functional proof](proof/final.ml)
establishes the following result for every 256-bit input.

| Input | Four-word result |
| --- | --- |
| `n = 0`, `p` or `2p` | Zero |
| All other inputs | `inverse_mod p n`, in the interval `[0,p)` |

The output region must be disjoint from the 4,616 code bytes. The input
and output regions may overlap, including at a byte offset. The code must
be loaded at an aligned PC. The subroutine returns to the initial X30 and
the frame permits the ABI clobbers and the 32 output bytes.

The [safety proof](safety/safe.ml) bounds all data accesses. The
[two-run proof](safety/independent.ml) shows that runs with the same
code address, pointers, return address and initial event list produce the
same 27 new events. The input words and unrelated registers may differ.
This is a constant-time result in the extended s2n-bignum ARM event model.
It makes no claim about physical timing, power or speculative execution.

| Theorem | Scope |
| --- | --- |
| `TURN_FOLD_N_CORRECT` | Correct memory output at the RET instruction after 7,978 steps |
| `TURN_FOLD_SUBROUTINE_N_CORRECT` | Correct output, canonical bound and return in 7,979 steps |
| `TURN_FOLD_SUBROUTINE_CORRECT` | The corresponding ordinary `ensures` contract |
| `TURN_FOLD_SAFE` | Public event function and memory bounds up to RET |
| `TURN_FOLD_SUBROUTINE_SAFE` | Public event function and memory bounds through RET |
| `TURN_FOLD_TRACE_INDEPENDENT` | Executions exist on both sides and all resulting event lists agree |

The 588 divsteps are arithmetic decisions. The 7,979 steps count
dynamically executed ARM instructions. Hardware cycle counts are
outside the proof.

## Reproduce

From this directory with the [replay environment](ENVIRONMENT.md) prepared, run

```sh
./do check
./do replay
```

The default `./do` also runs the full replay. Allow tens of minutes.
The launcher uses a read-only bind mount at `/work`, disables container
networking and never pulls an image. It needs a POSIX shell and Docker
on the host. All proof dependencies and Python are inside the image.

For acceptance, require a zero exit status and the final marker
`TF_REPLAY_PASS replay axioms=3 added=0`. The driver checks for HOL errors,
missing theorem markers, open hypotheses, changes in the startup axioms
and contract mismatches. It retains a short diagnostic tail in memory.
A pass on a smaller target only covers that target.

| Command | Use |
| --- | --- |
| `./do check` | Compare the source digest, ELF symbol, text digest and 1,154 literal opcodes |
| `./do machine` | Check the ELF assertion, decoder extensions and every execution-rule entry |
| `./do arithmetic` | Check the mathematical recurrence, termination and inverse |
| `./do control` | Check the exact control path, store footprint and return |
| `./do blocks` | Check SIMD, scalar handoffs, packing and correction lemmas |
| `./do scalar` | Check the initial 12 decisions and three scheduled 24-decision blocks |
| `./do loop` | Check the opening, loop invariant and 22 iterations |
| `./do functional` | Run all functional checks through the ABI theorems |
| `./do safety` | Independently replay the event, bounds and two-run proofs |
| `./do replay` | Check functional correctness and then safety in one fresh HOL process |
| `./do repl` | Start interactive HOL Light in the same Docker environment |

### Interactive inspection

From this directory run
`./do repl`. In the fresh HOL Light process, load the functional and
safety entry points in order.

```ocaml
use_file_raise_failure := true;;
needs "/work/proof/final.ml";;
needs "/work/safety/independent.ml";;
needs "/work/tools/audit_machine.ml";;
needs "/work/tools/audit_composition.ml";;
TURN_FOLD_SUBROUTINE_CORRECT;;
TURN_FOLD_SUBROUTINE_SAFE;;
TURN_FOLD_TRACE_INDEPENDENT;;
hyp TURN_FOLD_SUBROUTINE_CORRECT;;
axioms();;
```

Start a fresh session after changing a definition. An interactive prompt
can reappear after a failed load. Use the batch command for final validation.

### Optional independent checks

On a host with Python 3 and Clang's AArch64 assembler, the following checks
rebuild the source in a temporary directory, compare the full text and
exercise the target and replay rejection paths.

```sh
python3 -B tools/check_target.py --reassemble
python3 -B -m unittest discover -s tools
```

See [AUDIT.md](AUDIT.md) for the proof map, machine model, provenance and
trust boundary.
