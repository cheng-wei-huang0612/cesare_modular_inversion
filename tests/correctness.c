// SPDX-License-Identifier: MIT
#define _GNU_SOURCE

#include <errno.h>
#include <gmp.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>

#define DEFAULT_RANDOM_TESTS UINT64_C(1000000)
#define DEFAULT_SEED UINT64_C(0x25519)
#define FERMAT_RANDOM_TESTS UINT64_C(1024)

#include "invert.h"
extern int check_abi(uint64_t *, const uint64_t *);

struct test_context {
    mpz_t modulus;
    mpz_t exponent;
    mpz_t input;
    mpz_t residue;
    mpz_t expected;
    mpz_t actual;
    mpz_t product;
    mpz_t fermat;
    uint64_t cases;
    uint64_t calls;
};

static void print_words(const char *name, const uint64_t value[LIMBS])
{
    fprintf(stderr, "%s = 0x", name);
    for (int i = LIMBS - 1; i >= 0; --i) fprintf(stderr, "%016" PRIx64, value[i]);
    fputc('\n', stderr);
}

static int fail_case(const char *label, const char *reason,
                     const uint64_t input[LIMBS], const uint64_t expected[LIMBS],
                     const uint64_t actual[LIMBS])
{
    fprintf(stderr, "FAIL [%s]: %s\n", label, reason);
    print_words("input   ", input);
    print_words("expected", expected);
    print_words("actual  ", actual);
    return -1;
}

static void import_words(mpz_t value, const uint64_t words[LIMBS])
{
    mpz_import(value, LIMBS, -1, sizeof(words[0]), 0, 0, words);
}

static void export_words(uint64_t words[LIMBS], const mpz_t value)
{
    size_t count = 0;
    memset(words, 0, LIMBS * sizeof(words[0]));
    if (mpz_sizeinbase(value, 2) > 64*LIMBS) abort();
    mpz_export(words, &count, -1, sizeof(words[0]), 0, 0, value);
}

static int run_case(struct test_context *ctx, const char *label,
                    const uint64_t input[LIMBS], int check_fermat)
{
    uint64_t input_copy[LIMBS];
    uint64_t output[LIMBS];
    uint64_t expected_words[LIMBS];
    uint64_t alias[LIMBS];

    memcpy(input_copy, input, sizeof(input_copy));
    import_words(ctx->input, input);
    mpz_mod(ctx->residue, ctx->input, ctx->modulus);

    if (mpz_sgn(ctx->residue) == 0) {
        mpz_set_ui(ctx->expected, 0);
    } else if (mpz_invert(ctx->expected, ctx->residue, ctx->modulus) == 0) {
        fprintf(stderr, "GMP unexpectedly found no inverse [%s]\n", label);
        return -1;
    }
    export_words(expected_words, ctx->expected);

    if (check_abi(output, input))
        return fail_case(label, "ABI violation", input_copy, expected_words, output);
    ctx->calls++;
    if (memcmp(input, input_copy, sizeof(input_copy)) != 0) {
        return fail_case(label, "input was modified", input_copy,
                         expected_words, output);
    }
    if (memcmp(output, expected_words, sizeof(output)) != 0) {
        return fail_case(label, "GMP inverse mismatch", input_copy,
                         expected_words, output);
    }

    import_words(ctx->actual, output);
    if (mpz_cmp(ctx->actual, ctx->modulus) >= 0) {
        return fail_case(label, "output is not canonical", input_copy,
                         expected_words, output);
    }

    if (mpz_sgn(ctx->residue) != 0) {
        mpz_mul(ctx->product, ctx->residue, ctx->actual);
        mpz_mod(ctx->product, ctx->product, ctx->modulus);
        if (mpz_cmp_ui(ctx->product, 1) != 0) {
            return fail_case(label, "input * output is not 1 modulo p",
                             input_copy, expected_words, output);
        }
    } else if (mpz_sgn(ctx->actual) != 0) {
        return fail_case(label, "zero residue did not return zero",
                         input_copy, expected_words, output);
    }

    if (check_fermat) {
        mpz_powm(ctx->fermat, ctx->residue, ctx->exponent, ctx->modulus);
        if (mpz_cmp(ctx->actual, ctx->fermat) != 0) {
            return fail_case(label, "Fermat inverse mismatch", input_copy,
                             expected_words, output);
        }
    }

    memcpy(alias, input, sizeof(alias));
    INVERT(alias, alias);
    ctx->calls++;
    if (memcmp(alias, expected_words, sizeof(alias)) != 0) {
        return fail_case(label, "in-place alias mismatch", input_copy,
                         expected_words, alias);
    }

    ctx->cases++;
    return 0;
}

static uint64_t splitmix64(uint64_t *state)
{
    uint64_t value;
    *state += UINT64_C(0x9e3779b97f4a7c15);
    value = *state;
    value = (value ^ (value >> 30)) * UINT64_C(0xbf58476d1ce4e5b9);
    value = (value ^ (value >> 27)) * UINT64_C(0x94d049bb133111eb);
    return value ^ (value >> 31);
}

static int boundary(struct test_context *ctx, mpz_t value, const char *label)
{
    uint64_t words[LIMBS];
    if (mpz_sgn(value) < 0 || mpz_sizeinbase(value, 2) > 64*LIMBS) return 0;
    export_words(words, value);
    return run_case(ctx, label, words, 1);
}

static int run_fixed_cases(struct test_context *ctx)
{
    mpz_t value;
    mpz_init(value);
    int result = -1;
    /* Includes high unused field bits for primes narrower than the storage. */
    for (int bit = 0; bit <= LIMBS * 64; bit++) {
        mpz_ui_pow_ui(value, 2, bit);
        mpz_sub_ui(value, value, 1);
        for (int j = 0; j < 3; j++, mpz_add_ui(value, value, 1))
            if (boundary(ctx, value, "power of two")) goto done;
    }
    unsigned int upper = LIMBS*64 - mpz_sizeinbase(ctx->modulus, 2);
    for (unsigned int bit = 0; bit <= upper; bit++) {
        mpz_mul_2exp(value, ctx->modulus, bit);
        mpz_sub_ui(value, value, 1);
        for (int j = 0; j < 3; j++, mpz_add_ui(value, value, 1))
            if (boundary(ctx, value, "multiple of p")) goto done;
    }
    mpz_ui_pow_ui(value, 2, 64*LIMBS);
    mpz_sub_ui(value, value, 1);
    mpz_fdiv_q(value, value, ctx->modulus);
    mpz_mul(value, value, ctx->modulus);
    result = boundary(ctx, value, "largest multiple");
done:
    mpz_clear(value);
    return result;
}

static int run_integer_patterns(struct test_context *ctx)
{
    int64_t value;
    uint64_t words[LIMBS];

    for (value = -4000; value <= 4000; value++) {
        const uint64_t extension = value < 0 ? UINT64_MAX : 0;
        words[0] = (uint64_t)value;
        for (int i = 1; i < LIMBS; ++i) words[i] = extension;
        if (run_case(ctx, "integer-bit-pattern", words, 1) != 0) {
            fprintf(stderr, "integer value = %" PRId64 "\n", value);
            return -1;
        }
    }
    return 0;
}

static int run_random_cases(struct test_context *ctx, uint64_t count,
                            uint64_t seed)
{
    uint64_t state = seed;
    uint64_t words[LIMBS];
    uint64_t i;

    for (i = 0; i < count; i++) {
        for (int j = 0; j < LIMBS; ++j) words[j] = splitmix64(&state);
        if (run_case(ctx, "random", words, i < FERMAT_RANDOM_TESTS) != 0) {
            fprintf(stderr, "random case = %" PRIu64 ", seed = 0x%016"
                            PRIx64 "\n",
                    i, seed);
            return -1;
        }
    }
    return 0;
}

static void *guarded_page(size_t page_size)
{
    unsigned char *mapping = mmap(NULL, 3 * page_size, PROT_NONE,
                                  MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (mapping == MAP_FAILED) {
        return NULL;
    }
    if (mprotect(mapping + page_size, page_size, PROT_READ | PROT_WRITE) != 0) {
        const int saved_errno = errno;
        munmap(mapping, 3 * page_size);
        errno = saved_errno;
        return NULL;
    }
    return mapping;
}

static int run_guard_page_tests(struct test_context *ctx)
{
    static const uint64_t one[LIMBS] = {1, 0, 0, 0};
    const long page_size_long = sysconf(_SC_PAGESIZE);
    size_t page_size;
    unsigned char *input_mapping;
    unsigned char *output_mapping;
    size_t placement;

    if (page_size_long <= 0) {
        fprintf(stderr, "sysconf(_SC_PAGESIZE) failed\n");
        return -1;
    }
    page_size = (size_t)page_size_long;
    input_mapping = guarded_page(page_size);
    output_mapping = guarded_page(page_size);
    if (input_mapping == NULL || output_mapping == NULL) {
        perror("guard-page allocation");
        if (input_mapping != NULL) {
            munmap(input_mapping, 3 * page_size);
        }
        if (output_mapping != NULL) {
            munmap(output_mapping, 3 * page_size);
        }
        return -1;
    }

    for (placement = 0; placement < 2; placement++) {
        const size_t offset = placement == 0 ? 0 : page_size - sizeof(one);
        uint64_t *input = (uint64_t *)(input_mapping + page_size + offset);
        uint64_t *output = (uint64_t *)(output_mapping + page_size + offset);

        memcpy(input, one, sizeof(one));
        memset(output, 0, sizeof(one));
        INVERT(output, input);
        ctx->calls++;
        if (memcmp(input, one, sizeof(one)) != 0 ||
            memcmp(output, one, sizeof(one)) != 0) {
            fprintf(stderr, "FAIL [guard-page]: out-of-place mismatch\n");
            munmap(input_mapping, 3 * page_size);
            munmap(output_mapping, 3 * page_size);
            return -1;
        }

        memcpy(input, one, sizeof(one));
        INVERT(input, input);
        ctx->calls++;
        if (memcmp(input, one, sizeof(one)) != 0) {
            fprintf(stderr, "FAIL [guard-page]: in-place mismatch\n");
            munmap(input_mapping, 3 * page_size);
            munmap(output_mapping, 3 * page_size);
            return -1;
        }
    }

    munmap(input_mapping, 3 * page_size);
    munmap(output_mapping, 3 * page_size);
    return 0;
}

static int parse_u64(const char *text, uint64_t *value)
{
    char *end = NULL;
    unsigned long long parsed;

    errno = 0;
    parsed = strtoull(text, &end, 0);
    if (*text == '-' || errno != 0 || end == text || *end != '\0') {
        return -1;
    }
    *value = (uint64_t)parsed;
    return 0;
}

int main(int argc, char **argv)
{
    struct test_context ctx;
    uint64_t random_tests = DEFAULT_RANDOM_TESTS;
    uint64_t seed = DEFAULT_SEED;
    int result = EXIT_FAILURE;

    if (argc != 1 && argc != 3) {
        fprintf(stderr, "usage: %s [random-tests seed]\n", argv[0]);
        return EXIT_FAILURE;
    }
    if (argc == 3 &&
        (parse_u64(argv[1], &random_tests) != 0 ||
         parse_u64(argv[2], &seed) != 0)) {
        fprintf(stderr, "invalid random test count or seed\n");
        return EXIT_FAILURE;
    }

    mpz_inits(ctx.modulus, ctx.exponent, ctx.input, ctx.residue, ctx.expected,
              ctx.actual, ctx.product, ctx.fermat, NULL);
    if (mpz_set_str(ctx.modulus, PRIME_HEX, 0)) abort();
    mpz_sub_ui(ctx.exponent, ctx.modulus, 2);
    ctx.cases = 0;
    ctx.calls = 0;

    const char *replay = getenv("CASE");
    if (replay && *replay) {
        if (mpz_set_str(ctx.input, replay, 0) || mpz_sgn(ctx.input) < 0 ||
            mpz_sizeinbase(ctx.input, 2) > 64*LIMBS) {
            fprintf(stderr, "Invalid or oversized CASE\n");
            goto cleanup;
        }
        if (boundary(&ctx, ctx.input, "replay")) goto cleanup;
        puts("PASS replay with GMP, Fermat, ABI and alias checks");
        result = EXIT_SUCCESS;
        goto cleanup;
    }

    printf("Random inputs: %" PRIu64 ", seed: 0x%016" PRIx64 "\n",
           random_tests, seed);
    fflush(stdout);
    if (run_fixed_cases(&ctx) != 0 ||
        run_integer_patterns(&ctx) != 0 ||
        run_random_cases(&ctx, random_tests, seed) != 0 ||
        run_guard_page_tests(&ctx) != 0)
        goto cleanup;

    printf("PASS: %" PRIu64 " inputs, %" PRIu64
           " assembly calls, including guard-page checks\n",
           ctx.cases, ctx.calls);
    result = EXIT_SUCCESS;

cleanup:
    mpz_clears(ctx.modulus, ctx.exponent, ctx.input, ctx.residue, ctx.expected,
               ctx.actual, ctx.product, ctx.fermat, NULL);
    return result;
}
