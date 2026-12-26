# Proof and audit guide

## Verification boundary

The public results are the unconditional register refinement and the three
functional theorems at the end of [proof/final.ml](proof/final.ml), the
event-function contracts in [safety/safe.ml](safety/safe.ml) and the
two-execution theorem in [safety/independent.ml](safety/independent.ml).
Here "unconditional" means there is no unproved refinement premise. The
code-loading, argument and nonoverlap conditions of each Hoare triple
still apply. The internal `TF_*_IF_REGISTERS` implications in
[proof/composition.ml](proof/composition.ml) are applied to the proved
`TURN_FOLD_REGISTERS` theorem before publication.

The result concerns the bytes of the single AArch64 function, interpreted
with the local decoder and the pinned s2n-bignum instruction and event
semantics. It does not verify a C caller, linker, loader, benchmark,
scheduler, compiler or processor implementation.

## Recorded validation

On 2026-12-27 (UTC+8), the imported proof passed a fresh `./do replay`
in the pinned image below. The run returned status 0 in 1,623.4 seconds
and ended with `TF_REPLAY_PASS replay axioms=3 added=0`. The top-level
verifier also matched all 4,616 bytes of the public and benchmark entries
to the ELF used by the proof. The replay used the original image. The
public Dockerfile is a separate rebuild recipe.

The earlier `./do replay` completed on 2026-12-25 in the
Asia/Taipei time zone. A fresh container returned exit status 0 after
1,958.3 seconds. The driver reported 74 successful closure checks,
including the public functional and safety results, and no HOL load
errors. All three startup axioms were preserved with zero additions.
Two development replays also reached the complete functional and safety
contracts. Runtime varies with host load.

The standalone loop and safety targets passed independently. Reassembling
the source reproduced the entire text section. A separate
inspection compared all 105 extended decodes with LLVM 18, including
register numbers, lane indices and the XZR alias. The replay checks the
instruction families and positions. The LLVM comparison is an external
cross-check.

The target check, reassembly and 13 Python tests also passed after copying
the directory to a different location containing whitespace. The tests
exercise rejection paths in the input and transcript checkers. None of
those tests substitute for the kernel replay.

## Reproduction environment

| Component | Recorded value |
| --- | --- |
| Docker image ID used by [do](do) | `sha256:b8f6e387063390cbdb5a9b23779bc0aadf9e8f3a1d76be49c4264b0670b4c6fc` |
| Container architecture | Linux amd64 |
| HOL Light checkout in the image | `924faf0c3471a04174ffdeb8576ce7cabcb92d64` at `/home/opam/hol-light` |
| s2n-bignum checkout in the image | `cba3956c7a20d22f08ef6f49fe162e9d7c07867c` at `/opt/s2n-bignum` |
| HOL Light Divstep sources | `Divstep/idivstep.ml` and `Divstep/divstep_bounds.ml` in the HOL Light checkout |
| Interactive OCaml and container Python | 5.4.1 and 3.11.2 |
| Independent reassembly on the host | Ubuntu Clang 18.1.3, target `aarch64-linux-gnu` |

The image is an external prerequisite. Set HOL_IMAGE to the rebuilt image or the recorded immutable image ID. It mounts only this verification directory, read-only, without
network access. The proof driver uses `./hol.sh` with `LINE_EDITOR=env`.
The production and benchmark directories are never mounted.

## Code identity

The snapshot comes from
`inversion_mod_p25519/efficiencylab/x24_pipeline/schedule/opt/turn_fold.opt.d3cf4f1d5bee67d0.S`.
The public source exports a different name. The top-level verifier checks its code bytes.

| Item | SHA-256 |
| --- | --- |
| [Assembly](asm/turn_fold.opt.d3cf4f1d5bee67d0.S) | `d3cf4f1d5bee67d0eb24517a0fa4d4a3ca4ca8e265913a84653197442e1c8a32` |
| [ELF as shipped](asm/turn_fold.elf) | `dfaa282518df9dca2c4ab1a18767d0a8a75fa4075dff47a54ad1ea61e8c32cf8` |
| Executable `.text` | `54e72e2d29daec21ccfb54ba06cbd5dde9b3d3fc7bdd4f888452ad9f1fd06db6` |

[check_target.py](tools/check_target.py) checks the source hash, AArch64
little-endian relocatable ELF, the global function symbol at text offset
zero, the absence of text relocations, all 4,616 executable bytes and the
complete literal opcode list. The ELF file hash above records the shipped
container for the text. Reassembly compares the executable bytes and symbol
properties so incidental non-code metadata may vary.

Inside HOL, [machine_code.ml](model/machine_code.ml) uses
`define_assert_from_elf` with [opcodes.ml](model/opcodes.ml).
`ARM_MK_EXEC_RULE` builds an execution table. The audit checks its length
and exactly one hypothesis-free entry at each four-byte boundary.
Instruction numbers below are one-based. Index `i` is the instruction at
`pc + 4 * (i - 1)`. The alignment NOP at 488 is part of the target.

## Decoder and instruction assumptions

[base.ml](model/base.ml) loads the local instruction definitions after the
pinned ARM instruction file. It then loads the upstream decoder and the
[local extension](model/decode.ml) before parsing `arm.ml`. The parser
interface is restored afterwards. The resulting `arm` relation uses
`x24_decode`. The theorem `X24_DECODE_EXTENDS_UPSTREAM` proves that every
existing successful decode is preserved. The fallback is selected only for
an upstream `NONE`.

Of the 1,154 static sites, 1,049 decode upstream. The following 105 use
the fallback. [audit_machine.ml](tools/audit_machine.ml) checks both the
positions and the selected operations against the disassembly inventory.

| AArch64 form | Sites | Operation used in HOL |
| --- | ---: | --- |
| XTN2 4S | 7 | Local narrowing with preserved low half |
| NEG 4S | 3 | Vector subtraction from zero |
| SSHLL2 2D, shift 0 (SXTL2) | 1 | Local sign extension of the high two lanes |
| SMULL 2D, indexed | 9 | Upstream signed widening vector product |
| SMLAL 2D, indexed | 37 | Upstream signed widening multiply-add |
| SMLAL2 2D, indexed | 43 | Upstream upper-half widening multiply-add |
| SMLSL 2D, indexed | 3 | Upstream signed widening multiply-subtract |
| Scalar SMULL and SMADDL | 2 | Local signed 32 by 32 product plus 64-bit accumulator |

The additional DUP pattern inherited from the FF decoder has no fallback
site in this object. The custom semantics are in
[instruction.ml](model/instruction.ml). In particular, instruction 203 is
SXTL2, 1077 is SMADDL with XZR as accumulator and 1083 is SMADDL with
X17 as accumulator. The decoder audit is a consistency check. Agreement
of the machine model with physical ARM hardware remains a trust assumption.

To inspect the sites, run

```sh
llvm-objdump-18 -d --no-show-raw-insn asm/turn_fold.elf
```

## Proof map

| Static instructions | Dynamic count | Main link |
| --- | ---: | --- |
| 1–190 | 190 | [TF_ENTRY_N](proof/entry.ml) reduces the input, prepares the radix representation and performs the first 12 divsteps |
| 191–488 | 298 | [TF_OPENING_N](proof/opening.ml) applies the scaled first matrix and prepares a 24-step matrix |
| 489–813 | 7,150 | [TF_LOOP_N](proof/loop.ml) composes 22 iterations of 325 instructions |
| 814–1074 | 261 | [TF_TAIL_N](proof/tail.ml) consumes the delayed matrix while the scalar lane computes the last matrix |
| 1075–1108 | 34 | [TF_DOT_N](proof/dot.ml) produces nine column products and the sign test |
| 1109–1132 | 24 | [TF_CHUNKS_N](proof/chunks.ml) cancels low bits and conditionally negates five signed chunks |
| 1133–1151 | 19 | [TF_PACK_AND_CORRECT_N](proof/pack.ml) propagates carries and corrects the representative |
| 1152–1153 | 2 | [TF_FINAL_STORES_VALUE_N_CORRECT](proof/stores.ml) writes four output words |
| 1154 | 1 | [TF_LIFT_RET](proof/composition.ml) uses the preserved return address |

The first 488 instructions and 22 iterations give 7,638 instructions to
the exit. The closing 338 instructions produce four result registers.
Two stores and the return bring the total to 7,979.

### Scalar decisions and delayed row updates

The mathematical initial state is `(1,p,n mod p)`. The first 12 decisions
use 36 low bits. [prefix.ml](arithmetic/prefix.ml) shows that 24 low bits
remain valid after the prefix. The first matrix is scaled by `2^12` so
that its row update uses the common divisor `2^24`.

For odd delta `d = 2k + 1`, the encoded delta update is `-k` on a swap
and `k + 1` otherwise. [paired_delta.ml](arithmetic/paired_delta.ml) and
[pair.ml](proof/pair.ml) link this representation to the machine's paired
decisions. [scalar.ml](proof/scalar.ml) lists separate instruction cuts
for the opening, loop and closing schedules. The proof checks 12 pairs
for each schedule. The scalar and SIMD instruction streams are interleaved.
[merge.ml](proof/merge.ml) combines projections of the same execution
using equal step counts and `ENSURES_N_CONJ`.

At regular boundary `i`, [rounds.ml](arithmetic/rounds.ml) identifies
the resident F and G after `t = 12 + 24*i` decisions. The V and S rows
satisfy `F = nV mod p` and `G = nS mod p`. Each row has eight unsigned
30-bit limbs and a signed top limb. A pending matrix advances the state
by 24 more decisions. The scalar delta is already at `t + 24`.
[resident.ml](proof/resident.ml) connects this invariant to the delayed
matrix in Q18, the live low words and the constants in
[layout.ml](model/layout.ml). In particular Q28 contains four 24-bit masks.

The opening establishes boundary 0. The loop reaches boundary 22 and
the closing update reaches 23. The resident rows then represent decision
564 and the pending matrix reaches decision 588. This accounts for
`12 + 24 + 22*24 + 24 = 588` decisions. The proof uses
`IDIVSTEP_ENDTOEND_BITS_SIMPLE` from the pinned Divstep library to establish
termination. [result.ml](arithmetic/result.ml) proves the pipeline's
inverse-or-zero specification.

### Last row and sign

The closing update preserves full V and S and enough F and G bits to
recover the final sign. [sign.ml](proof/sign.ml) transports the low
48-bit congruences through the signed multiply-add. Bits 24 through 47
contain the negation of the final F modulo `2^24`. When the input is a
unit, F is +1 or −1, so bit 47 decides the correction. For a multiple of
p the folded row is zero and both signs give the same result.

For the signed first row, the proof subtracts the high-column multiple
of p and calls the resulting integer R. With `m` the centered 24-bit
residue of `7064091 * R`, the fold is `(R + p*m) / 2^24`.
[fold.ml](arithmetic/fold.ml) proves exact divisibility and a strict
absolute bound of p. [columns.ml](arithmetic/columns.ml) connects this
integer to the nine column products and five radix-60 chunks. The upper
copy of the machine's repeated 32-bit factor vanishes under the 24-bit
extraction. [correction.ml](proof/correction.ml) proves that the final
mask, adds and XOR implement canonical correction. The four result words
are in X8, X3, X12 and X5 immediately before the stores.

### Event trace and memory safety

The safety proof has its own symbolic execution. It does not need an
input value, primality or any divstep hypotheses. In chronological order
the new events are

| Instruction | Count | Event |
| --- | ---: | --- |
| 1, 2 | 2 | Load 16 bytes at `x+16`, then 16 at `x` |
| 813 | 21 | Jump from `pc+3248` to `pc+1952` |
| 813 | 1 | Fall through from `pc+3248` to `pc+3252` |
| 1152, 1153 | 2 | Store 16 bytes at `z`, then 16 at `z+16` |
| 1154 | 1 | Jump from `pc+4612` to the initial X30 |

The model prepends new events. [events.ml](safety/events.ml) therefore
lists the newest event first. The full postcondition is
`read events t = APPEND (tf_trace pc x z ra) e`, with the original
history e unchanged as a suffix. [bounds.ml](safety/bounds.ml) proves
`memaccess_inbounds` for the two 32-byte regions modulo `2^64`. This
includes unaligned buffers. Operating-system page mappings and physical
faults are outside this model.

The two-run theorem quantifies over every pair of executions with matching
public state. It includes existence of both 7,979-step executions.
Neither equality of the data buffers nor equality of the output values
is required. The event model omits operand-dependent hardware latency
outside the modeled events, speculation, analog leakage and other
physical side channels.

## Source lineage and replay checks

The local proof reuses arithmetic lemmas and tactics from the project's
`inversion_mod_p25519/ff/invert25519_x24/proof/` tree and the earlier
`default/invert25519_x24/proof/x24_invert25519.ml` development. Source
range comments in [support.ml](arithmetic/support.ml) and
[termination.ml](arithmetic/termination.ml) record the extracted material.
The FF names on helper lemmas refer to those shared definitions. No older
executable, older end-to-end theorem or auxiliary object is imported.
The instruction cuts, constants, prefix, delayed matrix, branch, final
compression, ABI composition and trace proof target the pinned turn_fold
bytes.

[replay.py](tools/replay.py) starts a new HOL Light process, enables
exception propagation during file loads, checks the three startup axioms
and rejects a changed set. [audit.ml](tools/audit.ml) checks closed
theorems and compares conclusions up to alpha conversion.
[audit_functional.ml](tools/audit_functional.ml) checks the register,
core and ABI conclusions. [audit_safety.ml](tools/audit_safety.ml) checks
the counted trace and the three public safety theorems. The full driver
requires both sets of theorem markers and one success marker, with no
reported HOL error and exit status zero.

Use [README.md](README.md) for replay and inspection commands. The
trusted base includes the HOL Light kernel and runtime, the pinned
definitions of ARM, the local instruction extensions and the chosen
event observation model. The source-to-object comparison is an external
reproducibility check. The machine theorems themselves refer to the
explicit byte sequence.
