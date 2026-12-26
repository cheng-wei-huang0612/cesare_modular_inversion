/* SPDX-License-Identifier: MIT */
/* Fixed-budget two-class timing screen using public, synthetic inputs. */
#include <math.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
#include <unistd.h>
#include "invert.h"
#include "pmu.h"

enum { BUDGET = 100000, WARM = 1000 };
typedef uint64_t value[LIMBS];
struct stats { double mean, m2, n; };
static volatile uint64_t sink;
static uint64_t state = 0x25519;

static uint64_t next(void)
{
    state ^= state << 13;
    state ^= state >> 7;
    state ^= state << 17;
    return state;
}

static void add(struct stats *s, double sample)
{
    double delta = sample - s->mean;
    s->mean += delta / ++s->n;
    s->m2 += delta * (sample - s->mean);
}

static double variance_of_mean(struct stats s)
{
    return s.m2 / (s.n * (s.n - 1));
}

static value inputs[BUDGET+WARM] __attribute__((aligned(64)));
static unsigned char labels[BUDGET+WARM];
static uint64_t samples[BUDGET+WARM];

/* Do all selection and PRNG work before opening the PMU. */
static void prepare(int control)
{
    const value fixed = {1};
    for (int i = 0; i < BUDGET+WARM; i += 2) {
        int first = next() & 1;
        for (int j = 0; j < 2; j++) {
            value random;
            for (int k = 0; k < LIMBS; k++) random[k] = next();
            random[LIMBS-1] &= UINT64_MAX >> (64*LIMBS - PRIME_BITS + 1);
            labels[i+j] = first ^ j;
            memcpy(inputs[i+j], (!control && labels[i+j]) ? random : fixed, sizeof fixed);
        }
    }
}

/* No label reads or statistical updates inside the collection loop. */
__attribute__((noinline)) static int collect(const char *core)
{
    value x __attribute__((aligned(64))), out __attribute__((aligned(64)));
    unsigned rejected = 0;
    pmu_start(core);
    for (int i = 0; i < BUDGET+WARM; i++) {
        memcpy(x, inputs[i], sizeof x);
        uint64_t cycles = 0;
        for (int retry = 0; !cycles && retry < 10000; retry++) {
            snapshot start, stop;
            pmu_read(start);
            INVERT(out, x);
            pmu_read(stop);
            cycles = pmu_delta(start, stop);
            sink ^= out[0];
            if (!cycles) {
                rejected++;
                if ((retry & 15) == 15) usleep(1000);
            }
        }
        if (!cycles) {
            puts("INCONCLUSIVE core migration");
            return 2;
        }
        samples[i] = cycles;
    }
    printf("rejected=%u ", rejected);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc != 3) return 2;
    const int control = !strcmp(argv[2], "control");
    if (!control && strcmp(argv[2], "screen")) return 2;
    prepare(control);
    if (collect(argv[1])) return 2;
    struct stats s[2] = {0};
    double peak = 0;
    for (int i = 0; i < BUDGET; i++) {
        add(&s[labels[WARM+i]], (double)samples[WARM+i]);
        if (i+1 == 10000 || i+1 == 50000 || i+1 == BUDGET) {
            double se = sqrt(variance_of_mean(s[0]) + variance_of_mean(s[1]));
            if (!(se > 0)) {
                puts("INCONCLUSIVE no observed variance");
                return 2;
            }
            double t = (s[0].mean - s[1].mean) / se;
            peak = fmax(peak, fabs(t));
            printf("n=%d t=%.3f ", i+1, t);
        }
    }
    printf("delta=%.3f %s\n", s[0].mean-s[1].mean, peak >= 4.5 ? "REVIEW" : "no signal");
    return peak >= 4.5;
}
