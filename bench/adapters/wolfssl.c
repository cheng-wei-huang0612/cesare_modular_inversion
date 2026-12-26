// SPDX-License-Identifier: MIT
#include <stdint.h>
extern void fe_invert(uint64_t *, const uint64_t *);
extern void fe_tobytes(unsigned char *, const uint64_t *);

void wolf_inverse(uint64_t *out, const uint64_t *in)
{
    uint64_t t[4];
    fe_invert(t, in);
    fe_tobytes((unsigned char *)out, t);
}
