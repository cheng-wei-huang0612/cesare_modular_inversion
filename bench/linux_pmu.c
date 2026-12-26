/* Hardware cycles for a single canonical field inversion. */
#define _GNU_SOURCE
#include <errno.h>
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include <linux/perf_event.h>
#include <sys/ioctl.h>
#include <sys/syscall.h>



#include "pmu.h"
static void die(const char *what) { perror(what); exit(1); }

static int fd;

void pmu_start(const char *core)
{
    (void)core;
    struct perf_event_attr attr = {
        .size = sizeof attr, .type = PERF_TYPE_HARDWARE, .config = PERF_COUNT_HW_CPU_CYCLES,
        .disabled = 1, .pinned = 1, .exclude_kernel = 1, .exclude_hv = 1,
        .read_format = PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
    };
    fd = syscall(SYS_perf_event_open, &attr, 0, -1, -1, PERF_FLAG_FD_CLOEXEC);
    if (fd < 0) die("perf_event_open");
    if (ioctl(fd, PERF_EVENT_IOC_ENABLE, 0)) die("enable PMU");
}

void pmu_read(snapshot s)
{
    struct { uint64_t cycles, enabled, running; } v;
    if (ioctl(fd, PERF_EVENT_IOC_DISABLE, 0)) die("disable PMU");
    ssize_t n;
    do { n = read(fd, &v, sizeof v); } while (n < 0 && errno == EINTR);
    if (n != sizeof v || !v.running || v.enabled != v.running) {
        fputs("Incomplete or multiplexed PMU read\n", stderr);
        exit(1);
    }
    s[0] = v.cycles;
    if (ioctl(fd, PERF_EVENT_IOC_ENABLE, 0)) die("enable PMU");
}

uint64_t pmu_delta(const snapshot a, const snapshot b)
{
    if (*b <= *a) { fputs("Non-advancing counter\n", stderr); exit(1); }
    return *b - *a;
}
