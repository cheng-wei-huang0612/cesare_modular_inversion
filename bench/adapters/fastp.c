/* FastP uses nine-word slots, including for P-384. All inputs here are
 * canonical, with scale 1 and the public (early exit) flag clear. */
#include <stdint.h>
#include <string.h>
#include "fastp.h"
#include "machine.h"

static const uint64_t prime[LIMBS] = { PRIME_WORDS };

#if defined(WITH_FASTP_C) || defined(WITH_FASTP_RUST) || defined(WITH_FASTP_NEON)
static uint64_t memory[MEMORY] __attribute__((aligned(64)));
enum { COUNT = (BITS + 6) / 60 + 1, PASSES = ((129 * BITS - 110 + 55) / 56 + 59) / 60 };
#endif

#ifdef WITH_FASTP_GO
extern void fastp_go_init(const uint64_t *, int);
extern void fastp_go_batch(uint64_t *, const uint64_t *, int, int, int, int);
#endif

void init_fastp(void)
{
#if defined(WITH_FASTP_C) || defined(WITH_FASTP_RUST) || defined(WITH_FASTP_NEON)
    memcpy(memory, prime, sizeof prime);
    fastp_new_modulus(memory, 0, COUNT);
#endif
#ifdef WITH_FASTP_NEON
    memory[MODE] = fastp_cpu() & (FASTP_DIT | FASTP_SB | FASTP_PAIRS);
#endif
#ifdef WITH_FASTP_GO
    fastp_go_init(prime, LIMBS);
#endif
}

#ifdef WITH_FASTP_NEON
extern machine fastp_run_neon384, fastp_run_neon521;

void bench_fastp_neon(uint64_t *out, const uint64_t *in)
{
    /* comb.c encodes word offsets in d, a and b. P starts at word zero.
     * END with n=0 stops after the one INVERT without a protocol wipe. */
    static const uint64_t program[] = {
        INVERT | (uint64_t)COUNT << 8 | (uint64_t)(SLOT*T1 | PASSES << 11) << 16
            | (uint64_t)(SLOT*T0) << 32 | (uint64_t)(SLOT*P) << 48,
        END
    };
    memcpy(memory + SLOT*T0, in, sizeof prime);
    machine *run = BITS == 384 ? fastp_run_neon384 : fastp_run_neon521;
    run(program, memory, NULL, NULL, NULL, NULL);
    memcpy(out, memory + SLOT*T1, sizeof prime);
}
#endif

#ifdef WITH_FASTP_C
void bench_fastp_c(uint64_t *out, const uint64_t *in)
{
    uint64_t x[9] = {0}, z[9];
    memcpy(x, in, sizeof prime);
    fastp_inverse(z, x, memory, COUNT, PASSES, 0);
    memcpy(out, z, sizeof prime);
}
#endif

#ifdef WITH_FASTP_RUST
extern void fastp_rust_inverse(uint64_t *, const uint64_t *, const uint64_t *, uint32_t);

void bench_fastp_rust(uint64_t *out, const uint64_t *in)
{
    uint64_t x[9] = {0}, z[9];
    memcpy(x, in, sizeof prime);
    fastp_rust_inverse(z, x, memory, BITS);
    memcpy(out, z, sizeof prime);
}
#endif

#ifdef WITH_FASTP_GO
void bench_fastp_go(uint64_t *out, const uint64_t *in)
{
    fastp_go_batch(out, in, 1, 0, 0, 0);
}

void bench_fastp_go_arm64(uint64_t *out, const uint64_t *in)
{
    fastp_go_batch(out, in, 1, 0, 0, 1);
}
#endif
