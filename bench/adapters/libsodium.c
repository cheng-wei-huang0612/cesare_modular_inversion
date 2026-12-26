// SPDX-License-Identifier: MIT
/* Common contract: nonzero canonical input, canonical output, both 32-byte LE. */
#include <stdint.h>
#include "private/common.h"
#include "safegcd.h"
typedef uint64_t fe25519[5];
#include "constants.h"

void sodium_inverse(uint64_t *out, const uint64_t *in)
{
    safegcd_invert((unsigned char *)out, (const unsigned char *)in, &fe25519_modulus);
}
