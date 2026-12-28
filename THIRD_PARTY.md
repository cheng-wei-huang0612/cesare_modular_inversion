# Third-party notices

The [MIT License](LICENSE) covers original work in this repository.
The external projects retain their respective licenses and notices.

- [HOL Light](https://github.com/jrh13/hol-light) and
  [s2n-bignum](https://github.com/awslabs/s2n-bignum) provide the proof
  environment. The local ARM model loader follows the s2n-bignum ARM
  proof base and the local model extensions build on those definitions.
  The s2n-bignum notice appears below.
- The [benchmark dependency manifest](bench/dependencies.json) gives
  exact upstream revisions and locations for the s2n divsteps fork,
  lib25519, blst, libsodium, CRRL, wolfSSL and
  [FastP from note 000002](https://github.com/anthropics/crypto-notes/tree/a9d52cd52f439085d5bcb306a8c318cd258878e9/notes/000002-fast-p521-p384).
  Their downloaded source files and
  linked comparison binaries are local build products. The adapters in
  this repository provide a common interface. Consult each pinned
  project's notices before redistributing a combined build.
- GMP is an optional installed dependency for comparisons and is required
  for the native reference tests. Its source is outside this repository.
- The original [aarch64-bench](https://github.com/mkannwischer/aarch64-bench)
  submodule retains its own license. Current build and benchmark targets
  work without initializing it.

## s2n-bignum

Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.

The upstream sources offer Apache-2.0, ISC or MIT-0.

### MIT-0 license

Copyright 2021-2024 Amazon.com, Inc. or its affiliates.

Permission is hereby granted, free of charge, to any person obtaining a
copy of this software and associated documentation files (the "Software"),
to deal in the Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, sublicense,
and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING
FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER
DEALINGS IN THE SOFTWARE.
