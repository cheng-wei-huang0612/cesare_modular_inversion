// SPDX-License-Identifier: MIT
#include <stdint.h>
extern void ct_inverse_mod_256(uint64_t *, const uint64_t *, const uint64_t *, const uint64_t *);
extern void redc_mont_256(uint64_t *, const uint64_t *, const uint64_t *, uint64_t);
extern void from_mont_256(uint64_t *, const uint64_t *, const uint64_t *, uint64_t);

void blst_inverse(uint64_t *out, const uint64_t *in)
{
    static const uint64_t p[4] = { -19ULL, -1ULL, -1ULL, 0x7fffffffffffffffULL };
    static const uint64_t aligned_p[4] = { -38ULL, -1ULL, -1ULL, -1ULL };
    const uint64_t n0 = 0x86bca1af286bca1bULL; /* -1/p mod 2^64 */
    uint64_t wide[8], t[4];
    /* The 512-step output represents 2^512 / in. Remove both factors of R. */
    ct_inverse_mod_256(wide, in, p, aligned_p);
    redc_mont_256(t, wide, p, n0);
    from_mont_256(out, t, p, n0);
}
