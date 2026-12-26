/* SPDX-License-Identifier: MIT */
#ifndef CESARE_INVERT_H
#define CESARE_INVERT_H
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif

/* Unsigned little-endian limbs. Every input bit is significant. The result is
 * canonical, with zero for a multiple of p. Exact in-place use is supported. */
void invert_p25519(uint64_t out[4], const uint64_t in[4]);
void invert_p384(uint64_t out[6], const uint64_t in[6]);
void invert_p521(uint64_t out[9], const uint64_t in[9]);

/* Original public symbols remain available at the same addresses. */
void invert25519(uint64_t out[4], const uint64_t in[4]);
void invert_p384_x30(uint64_t out[6], const uint64_t in[6]);
void invert_p521_x30(uint64_t out[9], const uint64_t in[9]);

#ifdef __cplusplus
}
#endif
#endif
