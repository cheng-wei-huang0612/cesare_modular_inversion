# Assembly and field manifests

## ABI

The target is little-endian AArch64 with Advanced SIMD. Include
[`invert.h`](../include/invert.h) or declare the same C prototype.
Pass the output pointer in X0 and the input pointer in X1. Supply
naturally aligned arrays of the exact number of 64-bit limbs. The return
type is `void`. No caller-provided scratch space is needed.

| Field | Public symbol | Legacy alias | Bytes per buffer |
| --- | --- | --- | ---: |
| p25519 | `invert_p25519` | `invert25519` | 32 |
| p384 | `invert_p384` | `invert_p384_x30` | 48 |
| p521 | `invert_p521` | `invert_p521_x30` | 72 |

Each alias and its public entry point have the same address. An ordinary
build exports both. For side-by-side tests, `-DINVERT_SYMBOL=my_name`
replaces both with one distinct symbol. The compiler handles the leading
underscore on Mach-O via the source macros. Use the compiler driver so
the preprocessor selects the correct platform directives.

A zero residue maps to zero. Callers that need to reject noninvertible
inputs must enforce their own protocol requirements. Output limbs encode
a canonical non-Montgomery integer. For p521 only the low nine bits of
the last **output** limb may be set. All 64 bits of that input limb
participate in inversion.

## Choosing a schedule

`make` selects `defaults.generic` unless the requested `CPU` has a
specific entry. `IMPL` takes precedence. Use `FIELD` as well for names
shared by several fields, such as `x30`. Selection does not alter clock
or power settings. Each invocation reassembles the requested objects.
Link only the requested field objects from `build/`.

| p25519 ID | Name | Origin |
| --- | --- | --- |
| `65a210bb6a4c` | `default_alt` | Earlier x24 implementation |
| `043d7a693cb3` | `x24_ff` | Generic and A76 default |
| `f8a6dea8cb0e` | `x24_a72` | [A72 schedule provenance](../provenance/pi4-import.json) |
| `d3cf4f1d5bee` | `turn_fold` | Fixed-register x24 with a HOL Light proof |
| `176fb6f46201` | `fvgs_innerloop` | Generated single30 candidate |

The p384 and p521 x30 imports are `b540194bbd52` and `1676c08cbb0a`.
Their original entry points used the `_x30` suffix. They are the sole
implementations of their fields. Candidate status records the review
stage independently of the test and timing evidence.

## Adding an implementation

1. Preserve the upstream bytes before changing the public names or
   directives. Use the first twelve hexadecimal characters of the
   upstream SHA-256 as the stable ID. Check for collisions within the field.
2. Place the self-contained file at
   `asm/aarch64/<field>/invert_<field>_<id>.S`. Follow a sibling's
   platform macros, public and legacy labels, and optional `INVERT_SYMBOL`.
   Keep origin comments and applicable license notices.
3. Add one item to [the field manifest](../fields/). Copy a sibling's
   keys and record the ID, unique name, algorithm, ISA, status, path,
   hashes and any proof. Use `candidate` for new work. No benchmark
   tables or C function lists need editing.
4. Check `make verify`, `make test FIELD=...`, `make check-ct FIELD=...`
   and the [full comparison](benchmarking.md) on the relevant hardware.
   Check both ELF and Mach-O before publishing a portable variant.
5. Review the independent evidence before editing an explicit default.
   Include the measured distribution and any workload or core regressions.
   A smaller median within the run-to-run range needs a repeat measurement.

To obtain a source digest and the relocatable code digest on AArch64,
set `SRC` to the path of the new assembly and run the following from the root.

```sh
mkdir -p build
cc -c "$SRC" -o build/candidate.o
PYTHONPATH=scripts python3 -B - "$SRC" <<'PY'
from pathlib import Path
from fields import sha, text_section
import sys
print(sha(Path(sys.argv[1]).read_bytes()))
print(sha(text_section(Path("build/candidate.o").read_bytes())))
PY
```

`sha256` covers the current source. `text_sha256` covers only executable
instruction bytes. `import_sha256` records the pre-migration source in this
project, and `upstream_sha256` records the unmodified input when known.
The oldest imported ID predates that record, so its upstream hash is null.
The ID remains stable through comment or symbol-only changes. Treat an
instruction change as a new implementation and revalidate any proof.

For a new field, add its modulus, bit length, limb count, symbols, default
and variants in a separate manifest. Add the C declarations to the public
header. Give field-specific external adapters their own domain checks
before listing them as competitors.
