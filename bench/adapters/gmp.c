/* Single-threaded benchmark adapters. Allocate the scratch space before timing. */
#include <gmp.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#if GMP_NUMB_BITS != 64
#error Expected 64-bit GMP limbs
#endif

static mpz_t p, x, y;
static mp_limb_t modulus[LIMBS], *scratch;

void init_gmp(void)
{
    if (mpz_init_set_str(p, PRIME_HEX, 0)) abort();
    mpz_init2(x, 64*LIMBS);
    mpz_init2(y, 64*LIMBS);
    mpz_export(modulus, NULL, -1, 8, 0, 0, p);
    scratch = calloc(mpn_sec_invert_itch(LIMBS), sizeof(*scratch));
    if (!scratch) abort();
}

void finish_gmp(void)
{
    free(scratch);
    mpz_clears(x, y, p, NULL);
}

void gmp_sec(uint64_t *out, const uint64_t *in)
{
    mp_limb_t a[LIMBS], r[LIMBS];
    memcpy(a, in, sizeof a);
    if (mpn_sec_invert(r, a, modulus, LIMBS, 128*LIMBS, scratch) != 1) abort();
    memcpy(out, r, sizeof r);
}

void gmp_var(uint64_t *out, const uint64_t *in)
{
    mpz_import(x, LIMBS, -1, 8, 0, 0, in);
    if (!mpz_invert(y, x, p)) abort();
    memset(out, 0, 8*LIMBS);
    mpz_export(out, NULL, -1, 8, 0, 0, y);
}
