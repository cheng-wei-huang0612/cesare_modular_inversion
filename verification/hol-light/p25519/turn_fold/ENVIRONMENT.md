# HOL Light replay environment

The replay uses HOL Light at `924faf0c3471a04174ffdeb8576ce7cabcb92d64`
and the ARM model from awslabs/s2n-bignum at
`cba3956c7a20d22f08ef6f49fe162e9d7c07867c`. The latter is separate from
the optional benchmark checkout. The two Divstep files are tracked by
this HOL Light revision. No extra proof tree is needed.

| HOL Light input | SHA-256 |
| --- | --- |
| `Divstep/idivstep.ml` | `3524bae4a1143ada1101d96d18a90ab8646f848f88140c686feceaca7d9081e1` |
| `Divstep/divstep_bounds.ml` | `ef22a20f0791f3968d5ccb7909fc1bbc6e060c81135008e65f62ce32ef23ca76` |

Use a local image matching the [audit](AUDIT.md) or build a replacement
from this directory. The build needs network access. It uses Debian 12,
OCaml 5.4.1, Camlp5 8.05.02 and the module build of HOL Light.
The base image and transitive package repositories can change. A rebuild
will have a different image ID. Always run the full replay to validate it.

```sh
docker build --platform linux/amd64 -t inversion-hol:local .
export HOL_IMAGE=inversion-hol:local
./do check
./do replay
```

The launcher selects the audited image ID if `HOL_IMAGE` is unset.
It creates a temporary container with the proof directory mounted
read-only and networking disabled. The terminal success marker must be
`TF_REPLAY_PASS replay axioms=3 added=0` with exit code zero.
From the repository root, `make proof` first compares the public and proof
instruction bytes. `make verify` checks identity and the Python checkers
offline without invoking HOL Light.
