#pragma once
#include <stdint.h>

#ifdef __APPLE__
struct counts { uint64_t instructions, cycles; };
typedef struct counts snapshot[2];
#else
typedef uint64_t snapshot[1];
#endif
void pmu_start(const char *core);
void pmu_read(snapshot s);
/* Zero means that the batch ran outside the requested performance level. */
uint64_t pmu_delta(const snapshot a, const snapshot b);
