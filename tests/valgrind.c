/* SPDX-License-Identifier: MIT */
#include <stdint.h>
#include <string.h>
#include <valgrind/memcheck.h>
#include "invert.h"

int main(void)
{
    if (!RUNNING_ON_VALGRIND) return 2;
    uint64_t x[LIMBS] = {0}, y[LIMBS];
    for (unsigned i = 0; i < 32; i++) {
        if (i != 0)
            for (int j = 0; j < LIMBS; j++)
                x[j] = (x[j] + 1 + j) * UINT64_C(0x9e3779b97f4a7c15);
        memcpy(y, x, sizeof x);
        VALGRIND_MAKE_MEM_UNDEFINED(x, sizeof x);
        INVERT(y, x);
        VALGRIND_MAKE_MEM_DEFINED(x, sizeof x);
        VALGRIND_MAKE_MEM_DEFINED(y, sizeof y);
        memcpy(y, x, sizeof x);
        VALGRIND_MAKE_MEM_UNDEFINED(y, sizeof y);
        INVERT(y, y);
        VALGRIND_MAKE_MEM_DEFINED(y, sizeof y);
    }
    return 0;
}
