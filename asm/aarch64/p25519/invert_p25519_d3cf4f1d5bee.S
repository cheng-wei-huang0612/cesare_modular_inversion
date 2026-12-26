// from turnfold
// SPDX-License-Identifier: MIT
// Fixed-register x24 control turn_fold.
// Options Plan(opening=(8, 19, 12), closing=(16, 53, 6), shorten=True, moves=((53, -2), (15, 1), (321, 1), (83, 1), (239, 2)), early_input=True)
// Base opt/pair_fold.opt.e301330baabd420e.s SHA256 e301330baabd420e80c31386ff0616a5f319ea9cdf46e0b6f07e326fc7e1b6e6
// Source pulse.py SHA256 8964c284e7c5cbf263ea064f9a331c7345faf3e5363fc088d1a3c2d0cadf2823
// Unformatted control SHA256 0cb2596d49ddb7d073cb57c6d552dac4a9b209c833c1527dc84051ce470e408f
// Direct Python emission. No new SLOTHY passes or spills.
// The final matrix negate and shift issue after the public back edge.
// Step count 12 + 24 + 22 * 24 + 24 = 588.
// Begin fixed-order function
.text
.p2align 6
#ifdef __APPLE__
#define CS_JOIN_(a,b) a##b
#define CS_JOIN(a,b) CS_JOIN_(a,b)
#define CS_ENTRY(n) CS_JOIN(_,n)
#else
#define CS_ENTRY(n) n
#endif
#ifndef INVERT_SYMBOL
#define INVERT_SYMBOL invert_p25519
.globl CS_ENTRY(invert25519)
#ifndef __APPLE__
.type invert25519, %function
#endif
CS_ENTRY(invert25519):
#define CS_LEGACY
#endif
.globl CS_ENTRY(INVERT_SYMBOL)
#ifndef __APPLE__
.type INVERT_SYMBOL, %function
#endif
CS_ENTRY(INVERT_SYMBOL):
    ldp x10, x16, [x1, #16]
    ldp x2, x12, [x1]
    mov x14, #19
    mov x4, #19
    mov x15, #38
    movk x4, #0xfffe, lsl #48
    cmp x16, #0
    mov x7, #0x1000000000
    orr x13, x16, #0x8000000000000000
    movi v31.4s, #19
    csel x16, x15, x14, mi
    adds x16, x2, x16
    neg x8, x16
    movi v28.4s, #0xff, msl #16
    adcs x9, x12, xzr
    sub x15, x14, x16
    movi v27.2d, #-1
    adcs x3, x10, xzr
    adcs x17, x13, xzr
    csel x5, x8, x15, cs
    csel x11, x14, xzr, cc
    subs x10, x16, x11
    sbcs x2, x9, xzr
    and x5, x5, #0xfffffffff
    sbcs x13, x3, xzr
    orr x5, x5, #0xc000000000000000
    sbc x14, x17, xzr
    dup v29.2d, x2
    dup v25.2d, x10
    mov x15, #0x3fffffff3fffffff
    sub x8, x15, #18
    mov v0.d[0], x8
    mov v1.d[0], x15
    mov v2.d[0], x15
    mov v3.d[0], x15
    mov x11, #0x7fff
    fmov d4, x11
    movz x12, #0x0020, lsl #16
    mov v31.s[1], w12
    movi v30.4s, #0x80, lsl #16
    movz x12, #0xca1b
    ushr v27.2d, v27.2d, #34
    movk x12, #0x006b, lsl #16
    tst x5, #1
    csel x16, x4, xzr, ne
    dup v23.2d, x13
    csel x4, x5, x4, ne
    sub x5, x5, x16
    cset x6, eq
    ushr v18.2d, v25.2d, #60
    add x2, x6, #1
    and x3, x14, #0x7fffffffffffffff
    tst x5, #2
    asr x5, x5, #1
    dup v22.2d, x3
    csel x14, x4, xzr, ne
    ushr v19.2d, v29.2d, #26
    csel x4, x5, x4, ne
    sli v18.2d, v29.2d, #4
    sub x5, x5, x14
    fmov d26, x3
    csneg x6, x2, x6, eq
    zip1 v20.2d, v18.2d, v19.2d
    ushr v18.2d, v29.2d, #56
    tst x5, #2
    asr x5, x5, #1
    ushr v19.2d, v23.2d, #52
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    ushr v24.2d, v23.2d, #22
    sli v18.2d, v23.2d, #8
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    ushr v21.2d, v22.2d, #18
    sli v19.2d, v22.2d, #12
    and v29.16b, v20.16b, v27.16b
    adds x2, x6, #2
    zip1 v18.2d, v18.2d, v24.2d
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ushr v20.2d, v26.2d, #48
    zip1 v23.2d, v19.2d, v21.2d
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    and v19.16b, v18.16b, v27.16b
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    xtn2 v4.4s, v20.2d
    xtn2 v1.4s, v29.2d
    tst x11, #2
    asr x5, x11, #1
    and v21.16b, v23.16b, v27.16b
    xtn2 v2.4s, v19.2d
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    cinv x6, x6, ge
    ushr v19.2d, v25.2d, #30
    xtn2 v3.4s, v21.2d
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    zip1 v18.2d, v25.2d, v19.2d
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    and v20.16b, v18.16b, v27.16b
    tst x11, #2
    asr x5, x11, #1
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    xtn2 v0.4s, v20.2d
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    asr x5, x11, #1
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    asr x5, x11, #1
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    dup v29.4s, w12
    csel x4, x5, x4, ge
    add x4, x4, x7
    adds x2, x6, #1
    add x5, x7, x11, asr #1
    ins v18.d[0], x4
    ins v18.d[1], x5
    shl v19.2D, v18.2D, #14
    srshr v18.2D, v18.2D, #50
    and x4, x4, #0xffffff
    orr x4, x4, #0xffffffe000000000
    sshr v21.2D, v19.2D, #51
    lsr x7, x7, #12
    and x5, x5, #0xffffff
    orr x5, x5, #0xc000000000000000
    uzp1 v25.4s, v21.4s, v18.4s
    neg v18.4S, v25.4S
    shl v19.4S, v18.4S, #18
    shl v18.4S, v18.4S, #12
    cneg x8, x4, gt
    tst x5, #1
    mov x1, #4096
    mov x3, #22
    csel x10, x8, xzr, ne
    ccmp x6, xzr, #0x8, ne
    add x11, x5, x10
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x11, #2
    asr x5, x11, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    sshll2 v21.2d, v18.4s, #0
    smull v25.2d, v18.2s, v0.s[0]
    smlal2 v25.2d, v18.4s, v0.s[2]
    mul v24.4s, v21.4s, v29.4s
    sshr v22.2d, v25.2d, #24
    and v26.16b, v24.16b, v28.16b
    smlal v22.2d, v19.2s, v0.s[1]
    smlal2 v22.2d, v19.4s, v0.s[3]
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    uzp1 v26.4s, v26.4s, v26.4s
    eor v26.16b, v26.16b, v30.16b
    sshr v23.2d, v22.2d, #30
    and v0.16b, v22.16b, v27.16b
    sub v24.4s, v26.4s, v30.4s
    smlal v23.2d, v19.2s, v1.s[0]
    smlal2 v23.2d, v19.4s, v1.s[2]
    smlsl v21.2d, v24.2s, v31.s[0]
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    sshr v20.2d, v23.2d, #30
    sshr v26.2d, v21.2d, #24
    and v18.16b, v23.16b, v27.16b
    smlal v20.2d, v19.2s, v1.s[1]
    smlal2 v20.2d, v19.4s, v1.s[3]
    sli v22.2d, v23.2d, #30
    umov x9, v22.d[0]
    umov x13, v22.d[1]
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    sli v0.2d, v18.2d, #32
    sshr v22.2d, v26.2d, #30
    and v5.16b, v26.16b, v27.16b
    sshr v25.2d, v20.2d, #30
    and v1.16b, v20.16b, v27.16b
    smlal v25.2d, v19.2s, v2.s[0]
    smlal2 v25.2d, v19.4s, v2.s[2]
    sshr v20.2d, v22.2d, #30
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    and v21.16b, v22.16b, v27.16b
    sshr v23.2d, v25.2d, #30
    smlal v23.2d, v19.2s, v2.s[1]
    smlal2 v23.2d, v19.4s, v2.s[3]
    and v26.16b, v25.16b, v27.16b
    mov v6.16b, v21.16b
    sli v6.2d, v21.2d, #32
    mov v7.16b, v6.16b
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    add x4, x4, x7
    tst x11, #2
    add x5, x7, x11, asr #1
    and x4, x4, #0xfffffffffe000fff
    and x5, x5, #0xfffffffffe000fff
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    mov v18.16b, v21.16b
    sli v5.2d, v21.2d, #32
    sshr v22.2d, v23.2d, #30
    sli v1.2d, v26.2d, #32
    smlal v22.2d, v19.2s, v3.s[0]
    smlal2 v22.2d, v19.4s, v3.s[2]
    sshr v2.2d, v22.2d, #30
    smlal v2.2d, v19.2s, v3.s[1]
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    smlal2 v2.2d, v19.4s, v3.s[3]
    and v3.16b, v2.16b, v27.16b
    sshr v21.2d, v2.2d, #30
    and v2.16b, v23.16b, v27.16b
    smlal v21.2d, v19.2s, v4.s[0]
    smlal2 v21.2d, v19.4s, v4.s[2]
    and v22.16b, v22.16b, v27.16b
    sshr v4.2d, v21.2d, #30
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    sli v2.2d, v22.2d, #32
    and v23.16b, v21.16b, v27.16b
    smlal v20.2d, v24.2s, v31.s[1]
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    csel x4, x5, x4, ge
    add x4, x4, #1, lsl #12
    add x5, x5, x10
    csinv x6, x2, x6, lt
    adds x2, x6, #1
    ins v21.d[0], x4
    add x5, x1, x5, asr #1
    sbfx x15, x4, #13, #25
    asr x12, x4, #37
    ins v21.d[1], x5
    sbfx x16, x5, #13, #25
    shl v25.2d, v21.2d, #26
    asr x10, x5, #37
    sshr v21.2d, v21.2d, #38
    add x11, x12, #1
    sli v3.2d, v23.2d, #32
    add x10, x10, #1
    sshr v25.2d, v25.2d, #39
    mul x12, x15, x9
    and v16.16b, v18.16b, v27.16b
    mul x14, x16, x9
    and v23.16b, v20.16b, v27.16b
    asr x5, x11, #1
    sshr v17.2d, v20.2d, #30
    asr x11, x10, #1
    usra v21.2d, v25.2d, #63
    xtn v18.2s, v25.2d
    madd x10, x5, x13, x12
    sli v16.2d, v23.2d, #32
    xtn2 v18.4s, v21.2d
    madd x16, x11, x13, x14
    ubfx x12, x10, #24, #24
    orr x4, x12, #0xffffffe000000000
    cneg x8, x4, gt
    tst x16, #0x1000000
    ubfx x10, x16, #24, #24
    orr x5, x10, #0xc000000000000000
.p2align 4
.Linvert25519_x24_turn_fold_loop:
    neg v18.4s, v18.4s
    shl v19.4s, v18.4s, #6
    sub x3, x3, #1
    csel x10, x8, xzr, ne
    ccmp x6, xzr, #0x8, ne
    add x11, x5, x10
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    adds x2, x6, #2
    smull v21.2d, v18.2s, v5.s[0]
    smlal2 v21.2d, v18.4s, v5.s[2]
    smull v25.2d, v18.2s, v0.s[0]
    smlal2 v25.2d, v18.4s, v0.s[2]
    mul v24.4s, v21.4s, v29.4s
    sshr v22.2d, v25.2d, #24
    smlal v22.2d, v19.2s, v0.s[1]
    and v26.16b, v24.16b, v28.16b
    smlal2 v22.2d, v19.4s, v0.s[3]
    uzp1 v26.4s, v26.4s, v26.4s
    eor v26.16b, v26.16b, v30.16b
    cneg x8, x4, gt
    tst x11, #2
    asr x5, x11, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    sshr v23.2d, v22.2d, #30
    and v0.16b, v22.16b, v27.16b
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    asr x5, x11, #1
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    sub v24.4s, v26.4s, v30.4s
    cneg x10, x10, ge
    cinv x6, x6, ge
    smlal v23.2d, v19.2s, v1.s[0]
    smlal2 v23.2d, v19.4s, v1.s[2]
    smlsl v21.2d, v24.2s, v31.s[0]
    sshr v20.2d, v23.2d, #30
    sshr v26.2d, v21.2d, #24
    and v18.16b, v23.16b, v27.16b
    smlal v20.2d, v19.2s, v1.s[1]
    smlal v26.2d, v19.2s, v5.s[1]
    smlal2 v26.2d, v19.4s, v5.s[3]
    smlal2 v20.2d, v19.4s, v1.s[3]
    sli v22.2d, v23.2d, #30
    umov x9, v22.d[0]
    umov x13, v22.d[1]
    sli v0.2d, v18.2d, #32
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cinv x6, x6, ge
    cneg x10, x10, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    sshr v22.2d, v26.2d, #30
    and v5.16b, v26.16b, v27.16b
    sshr v25.2d, v20.2d, #30
    smlal v22.2d, v19.2s, v6.s[0]
    and v1.16b, v20.16b, v27.16b
    smlal2 v22.2d, v19.4s, v6.s[2]
    smlal v25.2d, v19.2s, v2.s[0]
    smlal2 v25.2d, v19.4s, v2.s[2]
    sshr v20.2d, v22.2d, #30
    and v21.16b, v22.16b, v27.16b
    sshr v23.2d, v25.2d, #30
    smlal v20.2d, v19.2s, v6.s[1]
    smlal2 v20.2d, v19.4s, v6.s[3]
    asr x5, x11, #1
    cinv x6, x6, ge
    cneg x10, x10, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    smlal v23.2d, v19.2s, v2.s[1]
    smlal2 v23.2d, v19.4s, v2.s[3]
    and v26.16b, v25.16b, v27.16b
    sli v5.2d, v21.2d, #32
    sshr v25.2d, v20.2d, #30
    sshr v22.2d, v23.2d, #30
    sli v1.2d, v26.2d, #32
    smlal v22.2d, v19.2s, v3.s[0]
    smlal2 v22.2d, v19.4s, v3.s[2]
    smlal v25.2d, v19.2s, v7.s[0]
    sshr v2.2d, v22.2d, #30
    smlal2 v25.2d, v19.4s, v7.s[2]
    smlal v2.2d, v19.2s, v3.s[1]
    add x4, x4, x7
    tst x11, #2
    add x5, x7, x11, asr #1
    and x4, x4, #0xfffffffffe000fff
    and x5, x5, #0xfffffffffe000fff
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    smlal2 v2.2d, v19.4s, v3.s[3]
    and v6.16b, v20.16b, v27.16b
    sshr v26.2d, v25.2d, #30
    and v3.16b, v2.16b, v27.16b
    sshr v21.2d, v2.2d, #30
    and v2.16b, v23.16b, v27.16b
    smlal v26.2d, v19.2s, v7.s[1]
    and v18.16b, v25.16b, v27.16b
    smlal v21.2d, v19.2s, v4.s[0]
    smlal2 v21.2d, v19.4s, v4.s[2]
    sli v6.2d, v18.2d, #32
    smlal2 v26.2d, v19.4s, v7.s[3]
    and v22.16b, v22.16b, v27.16b
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cinv x6, x6, ge
    cneg x10, x10, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    sshr v4.2d, v21.2d, #30
    sshr v20.2d, v26.2d, #30
    and v7.16b, v26.16b, v27.16b
    smlal v20.2d, v19.2s, v16.s[0]
    smlal2 v20.2d, v19.4s, v16.s[2]
    sli v2.2d, v22.2d, #32
    sshr v18.2d, v20.2d, #30
    and v25.16b, v20.16b, v27.16b
    smlal v18.2d, v19.2s, v16.s[1]
    smlal2 v18.2d, v19.4s, v16.s[3]
    and v23.16b, v21.16b, v27.16b
    sli v7.2d, v25.2d, #32
    sshr v20.2d, v18.2d, #30
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csel x4, x5, x4, ge
    csinv x6, x2, x6, lt
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    smlal v20.2d, v19.2s, v17.s[0]
    smlal2 v20.2d, v19.4s, v17.s[2]
    smlal v20.2d, v24.2s, v31.s[1]
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    csel x4, x5, x4, ge
    add x4, x4, #1, lsl #12
    add x5, x5, x10
    csinv x6, x2, x6, lt
    adds x2, x6, #1
    ins v21.d[0], x4
    add x5, x1, x5, asr #1
    sbfx x15, x4, #13, #25
    asr x12, x4, #37
    ins v21.d[1], x5
    sbfx x16, x5, #13, #25
    shl v25.2d, v21.2d, #26
    asr x10, x5, #37
    sshr v21.2d, v21.2d, #38
    add x11, x12, #1
    sli v3.2d, v23.2d, #32
    add x10, x10, #1
    sshr v25.2d, v25.2d, #39
    mul x12, x15, x9
    and v16.16b, v18.16b, v27.16b
    mul x14, x16, x9
    and v23.16b, v20.16b, v27.16b
    asr x5, x11, #1
    sshr v17.2d, v20.2d, #30
    asr x11, x10, #1
    usra v21.2d, v25.2d, #63
    xtn v18.2s, v25.2d
    madd x10, x5, x13, x12
    sli v16.2d, v23.2d, #32
    xtn2 v18.4s, v21.2d
    madd x16, x11, x13, x14
    ubfx x12, x10, #24, #24
    orr x4, x12, #0xffffffe000000000
    cneg x8, x4, gt
    ubfx x10, x16, #24, #24
    tst x16, #0x1000000
    orr x5, x10, #0xc000000000000000
    cbnz x3, .Linvert25519_x24_turn_fold_loop
    neg v18.4s, v18.4s
    shl v19.4s, v18.4s, #6
    csel x10, x8, xzr, ne
    ccmp x6, xzr, #0x8, ne
    add x11, x5, x10
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    adds x2, x6, #2
    smull v21.2d, v18.2s, v5.s[0]
    smlal2 v21.2d, v18.4s, v5.s[2]
    smull v25.2d, v18.2s, v0.s[0]
    smlal2 v25.2d, v18.4s, v0.s[2]
    mul v24.4s, v21.4s, v29.4s
    sshr v22.2d, v25.2d, #24
    and v26.16b, v24.16b, v28.16b
    smlal v22.2d, v19.2s, v0.s[1]
    smlal2 v22.2d, v19.4s, v0.s[3]
    uzp1 v26.4s, v26.4s, v26.4s
    eor v26.16b, v26.16b, v30.16b
    sshr v23.2d, v22.2d, #30
    sub v24.4s, v26.4s, v30.4s
    smlal v23.2d, v19.2s, v1.s[0]
    smlal2 v23.2d, v19.4s, v1.s[2]
    smlsl v21.2d, v24.2s, v31.s[0]
    cneg x8, x4, gt
    tst x11, #2
    asr x5, x11, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    sshr v26.2d, v21.2d, #24
    smlal v26.2d, v19.2s, v5.s[1]
    smlal2 v26.2d, v19.4s, v5.s[3]
    sli v22.2d, v23.2d, #30
    umov x9, v22.d[0]
    umov x13, v22.d[1]
    sshr v22.2d, v26.2d, #30
    and v5.16b, v26.16b, v27.16b
    smlal v22.2d, v19.2s, v6.s[0]
    smlal2 v22.2d, v19.4s, v6.s[2]
    sshr v20.2d, v22.2d, #30
    and v21.16b, v22.16b, v27.16b
    smlal v20.2d, v19.2s, v6.s[1]
    smlal2 v20.2d, v19.4s, v6.s[3]
    sli v5.2d, v21.2d, #32
    sshr v25.2d, v20.2d, #30
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    add x4, x4, x7
    tst x11, #2
    add x5, x7, x11, asr #1
    and x4, x4, #0xfffffffffe000fff
    and x5, x5, #0xfffffffffe000fff
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    smlal v25.2d, v19.2s, v7.s[0]
    smlal2 v25.2d, v19.4s, v7.s[2]
    and v6.16b, v20.16b, v27.16b
    sshr v26.2d, v25.2d, #30
    smlal v26.2d, v19.2s, v7.s[1]
    and v18.16b, v25.16b, v27.16b
    sli v6.2d, v18.2d, #32
    smlal2 v26.2d, v19.4s, v7.s[3]
    sshr v20.2d, v26.2d, #30
    and v7.16b, v26.16b, v27.16b
    smlal v20.2d, v19.2s, v16.s[0]
    smlal2 v20.2d, v19.4s, v16.s[2]
    sshr v18.2d, v20.2d, #30
    and v25.16b, v20.16b, v27.16b
    smlal v18.2d, v19.2s, v16.s[1]
    smlal2 v18.2d, v19.4s, v16.s[3]
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    sli v7.2d, v25.2d, #32
    sshr v20.2d, v18.2d, #30
    smlal v20.2d, v19.2s, v17.s[0]
    smlal2 v20.2d, v19.4s, v17.s[2]
    smlal v20.2d, v24.2s, v31.s[1]
    sshr v17.2d, v20.2d, #30
    umov w17, v17.s[0]
    umov w3, v17.s[2]
    and v16.16b, v18.16b, v27.16b
    and v23.16b, v20.16b, v27.16b
    sli v16.2d, v23.2d, #32
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    adds x2, x6, #2
    cneg x8, x4, gt
    tst x5, #2
    asr x5, x5, #1
    csel x10, x8, xzr, ne
    ccmn x6, #1, #0x8, ne
    add x11, x5, x10
    csinv x6, x2, x6, lt
    csel x4, x5, x4, ge
    tst x11, #2
    csel x10, x4, xzr, ne
    ccmp x6, xzr, #0x8, ne
    asr x5, x11, #1
    cneg x10, x10, ge
    cinv x6, x6, ge
    csel x4, x5, x4, ge
    add x5, x5, x10
    tst x5, #2
    asr x5, x5, #1
    ccmn x6, #1, #0x8, ne
    csel x4, x5, x4, ge
    add x4, x4, #1, lsl #12
    sbfx x15, x4, #13, #25
    asr x12, x4, #37
    smull x17, w15, w17
    fmov d22, x15
    smull v31.2D, v5.2S, v22.S[0]
    add x11, x12, #1
    mul x12, x15, x9
    asr x5, x11, #1
    smaddl x17, w5, w3, x17
    fmov d25, x5
    madd x10, x5, x13, x12
    tst x10, #0x800000000000
    umov x10, v29.d[0]
    smlal2 v31.2D, v5.4S, v25.S[0]
    mov x16, #19
    smull v3.2D, v6.2S, v22.S[0]
    umov x2, v31.d[1]
    umov x12, v31.d[0]
    smlal2 v3.2D, v6.4S, v25.S[0]
    smull v21.2D, v16.2S, v22.S[0]
    smlal2 v21.2D, v16.4S, v25.S[0]
    smull v6.2D, v7.2S, v22.S[0]
    umov x14, v3.d[1]
    mul x15, x12, x10
    umov x8, v3.d[0]
    smlal2 v6.2D, v7.4S, v25.S[0]
    asr x9, x17, #15
    umov x11, v21.d[1]
    umov x4, v21.d[0]
    madd x7, x9, x16, x12
    add x12, x15, x9
    and x10, x17, #0x7fff
    umov x3, v6.d[1]
    umov x5, v6.d[0]
    sbfx x12, x12, #0, #24
    mov x15, #-19
    msub x16, x12, x16, x7
    orr x10, x10, x12, lsl #15
    ubfiz x17, x8, #36, #24
    add x17, x17, x2, lsl #6
    lsl x12, x11, #6
    and x11, x10, #0xffffff
    add x16, x17, x16, asr #24
    add x12, x12, x11, lsl #36
    and x11, x4, #0xffffff
    ubfiz x17, x5, #36, #24
    add x6, x12, x4, asr #24
    asr x10, x10, #24
    add x4, x17, x14, lsl #6
    lsl x12, x3, #6
    cneg x16, x16, ne
    add x12, x12, x11, lsl #36
    add x11, x4, x8, asr #24
    cneg x14, x6, ne
    add x12, x12, x5, asr #24
    cneg x10, x10, ne
    cneg x11, x11, ne
    cneg x12, x12, ne
    add x11, x11, x16, asr #60
    ubfx x16, x16, #0, #60
    add x12, x12, x11, asr #60
    orr x16, x16, x11, lsl #60
    ubfx x11, x11, #4, #56
    add x14, x14, x12, asr #60
    orr x11, x11, x12, lsl #56
    ubfx x12, x12, #8, #52
    add x10, x10, x14, asr #60
    orr x12, x12, x14, lsl #52
    ubfx x14, x14, #12, #48
    orr x14, x14, x10, lsl #48
    asr x10, x10, #63
    and x15, x10, x15
    adds x8, x16, x15
    adcs x3, x11, x10
    adcs x12, x12, x10
    adc x11, x14, x10
    eor x5, x11, x10, lsl #63
    stp x8, x3, [x0]
    stp x12, x5, [x0, #16]
    ret
#ifndef __APPLE__
.size INVERT_SYMBOL, .-INVERT_SYMBOL
#ifdef CS_LEGACY
.size invert25519, .-invert25519
#endif
.section .note.GNU-stack,"",%progbits
#endif
