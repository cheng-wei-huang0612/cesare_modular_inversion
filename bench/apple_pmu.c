/* Hardware cycles for a single canonical field inversion. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <pthread/qos.h>



#include "pmu.h"
static void die(const char *what) { perror(what); exit(1); }

/* XNU THSC_CPI_PER_PERF_LEVEL has one (instructions, cycles) pair per cluster. */
extern int thread_selfcounts(uint32_t, void *, size_t);
static int target;

void pmu_start(const char *core)
{
    target = !strcmp(core, "E");
    int error = pthread_set_qos_class_self_np(target ? QOS_CLASS_BACKGROUND :
                                              QOS_CLASS_USER_INTERACTIVE, 0);
    if (error) { errno = error; die("pthread_set_qos_class_self_np"); }
}

void pmu_read(snapshot s)
{
    if (thread_selfcounts(2, s, sizeof(snapshot))) die("thread_selfcounts");
}

uint64_t pmu_delta(const snapshot a, const snapshot b)
{
    for (int i = 0; i < 2; i++) {
        if (b[i].cycles < a[i].cycles || b[i].instructions < a[i].instructions) {
            fputs("PMU counters decreased\n", stderr);
            exit(1);
        }
    }
    int other = 1-target;
    if (a[other].cycles != b[other].cycles || a[other].instructions != b[other].instructions ||
        a[target].instructions == b[target].instructions) return 0;
    return b[target].cycles - a[target].cycles;
}
