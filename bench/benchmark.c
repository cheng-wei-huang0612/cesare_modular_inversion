/* Every timed function takes nonzero canonical input and produces canonical output. */
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "pmu.h"

typedef uint64_t field[LIMBS];
typedef void inverse(uint64_t *, const uint64_t *);
#define ENTRY(name, symbol) extern inverse symbol;
#include "entries.inc"
#undef ENTRY
extern inverse bench_empty;
static const struct { const char *name; inverse *fn; } entries[] = {
#define ENTRY(name, symbol) {name, symbol},
#include "entries.inc"
#undef ENTRY
    {"empty", bench_empty}
};
#ifdef WITH_GMP
void init_gmp(void);
void finish_gmp(void);
#endif
#ifdef WITH_FASTP
void init_fastp(void);
#endif
#ifdef WITH_FASTP_GO
extern inverse bench_fastp_go, bench_fastp_go_arm64;
void fastp_go_batch(uint64_t *, const uint64_t *, int, int, int, int);

static int go_entry(inverse *fn)
{
    return fn == bench_fastp_go || fn == bench_fastp_go_arm64;
}
#endif
enum { N = sizeof entries / sizeof *entries, EMPTY = N-1 };
static field stream[BATCH] __attribute__((aligned(32)));
static field start_value, output;
static volatile uint64_t sink;
static unsigned rejected;

static void vectors(const char *path, const char *mode)
{
    FILE *fp = fopen(path, "rb");
    if (!fp) { perror(path); exit(1); }
    struct { field x, y; } v;
    size_t count = 0;
    while (fread(&v, sizeof v, 1, fp) == 1) {
        if (!strcmp(mode,"check")) {
            for (int f = 0; f < EMPTY; f++) {
                field local;
                memcpy(local, v.x, sizeof local);
                memset(output, 0xa5, sizeof output);
                entries[f].fn(output, local);
                if (memcmp(output, v.y, sizeof output) || memcmp(local, v.x, sizeof local)) {
                    fprintf(stderr, "%s mismatch on input 0x", entries[f].name);
                    for (int j = LIMBS-1; j >= 0; j--) fprintf(stderr, "%016" PRIx64, v.x[j]);
                    fputc('\n',stderr);
                    exit(1);
                }
                /* The second link of a chain must recover a canonical input. */
#ifdef OWN_ONLY
                if (count == CASES-1) continue;
#endif
                entries[f].fn(local, output);
                if (memcmp(local,v.x,sizeof local) || memcmp(output,v.y,sizeof output)) abort();
            }
        }
        if (count == 0) memcpy(start_value,v.x,sizeof v.x);
        if (count >= 3 && count < 3+BATCH) memcpy(stream[count-3],v.x,sizeof v.x);
#ifdef WITH_FASTP_GO
        /* The timed Go loop crosses the language boundary once per batch.
         * Check its fixed, streaming and chained paths as well as scalar calls. */
        if (count == 4 && !strcmp(mode, "check")) {
            for (int f = 0; f < EMPTY; f++) {
                if (!go_entry(entries[f].fn)) continue;
                int arm = entries[f].fn == bench_fastp_go_arm64;
                fastp_go_batch(output, stream[0], 2, 0, 1, arm);
                if (memcmp(output, v.y, sizeof output)) abort();
                fastp_go_batch(output, v.x, 2, 0, 0, arm);
                if (memcmp(output, v.y, sizeof output)) abort();
                fastp_go_batch(output, v.x, 2, 1, 0, arm);
                if (memcmp(output, v.x, sizeof output)) abort();
                fastp_go_batch(output, v.x, 3, 1, 0, arm);
                if (memcmp(output, v.y, sizeof output)) abort();
            }
        }
#endif
        if (count == 1 && !strcmp(mode,"one")) memcpy(start_value,v.x,sizeof v.x);
        if (count == 2 && !strcmp(mode,"p-minus-one")) memcpy(start_value,v.x,sizeof v.x);
#ifdef OWN_ONLY
        if (count == CASES-1 && !strcmp(mode,"width-max")) memcpy(start_value,v.x,sizeof v.x);
#endif
        count++;
    }
    if (count != CASES || count < BATCH+3 || ferror(fp) || ftell(fp) != (long)(count*sizeof v))
        abort();
    fclose(fp);
}

__attribute__((noinline)) static int64_t measure(inverse *fn, int chain, int streaming)
{
    field pair[2] __attribute__((aligned(32)));
    for (int retry = 0; retry < 2000; retry++) {
        snapshot a, b;
        memcpy(pair[0], start_value, sizeof start_value);
        memcpy(pair[1], start_value, sizeof start_value);
        pmu_read(a);
#ifdef WITH_FASTP_GO
        if (go_entry(fn)) {
            fastp_go_batch(chain ? pair[BATCH&1] : output, streaming ? stream[0] : start_value,
                           BATCH, chain, streaming, fn == bench_fastp_go_arm64);
        } else
#endif
        if (chain) {
            for (int i = 0; i < BATCH; i++) fn(pair[(i+1)&1], pair[i&1]);
        } else if (streaming) {
            for (int i = 0; i < BATCH; i++) fn(output, stream[i]);
        } else {
            for (int i = 0; i < BATCH; i++) fn(output, start_value);
        }
        pmu_read(b);
        sink ^= chain ? pair[BATCH&1][0] : output[0];
        uint64_t cycles = pmu_delta(a,b);
        if (cycles) return cycles;
        rejected++;
        if ((retry & 15) == 15) usleep(1000);
    }
    fputs("Could not collect a batch on the requested core type\n",stderr);
    exit(1);
}

static int cmp(const void *a, const void *b)
{
    int64_t x = *(const int64_t *)a, y = *(const int64_t *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv)
{
    if (argc != 6) return 2;
    const char *mode = argv[3];
    int samples = atoi(argv[4]), warmup = atoi(argv[5]);
    if (samples < 3 || samples > 5001 || !(samples & 1) || warmup < 0) return 2;
#ifdef WITH_GMP
    init_gmp();
#endif
#ifdef WITH_FASTP
    init_fastp();
#endif
    vectors(argv[1], mode);
    if (strcmp(mode,"check")) {
        int64_t raw[N][samples];
        int chain = !strcmp(mode,"chain"), streaming = !strcmp(mode,"stream");
        pmu_start(argv[2]);
        for (int j = -warmup; j < samples; j++) {
            for (int i = 0; i < N; i++) {
                int f = (i + (j < 0 ? 0 : j)) % N;
                int64_t cycles = measure(entries[f].fn, chain, streaming);
                if (j >= 0) raw[f][j] = cycles;
            }
        }
        for (int f = 0; f < EMPTY; f++) {
            for (int j = 0; j < samples; j++) raw[f][j] -= raw[EMPTY][j];
            qsort(raw[f],samples,sizeof(int64_t),cmp);
            printf("%s %.6f %.6f %.6f %u\n",entries[f].name,
                   raw[f][samples/10]/(double)BATCH,raw[f][samples/2]/(double)BATCH,
                   raw[f][samples*9/10]/(double)BATCH,rejected);
        }
    }
#ifdef WITH_GMP
    finish_gmp();
#endif
    return 0;
}
