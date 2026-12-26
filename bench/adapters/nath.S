/* Nath's assembly uses v8-v15 as temporaries. Preserve their ABI-saved halves. */
.text
.p2align 4
#ifdef __APPLE__
.globl _nath_inverse
_nath_inverse:
#else
.globl nath_inverse
nath_inverse:
#endif
    stp x29, x30, [sp, #-80]!
    mov x29, sp
    stp d8, d9, [sp, #16]
    stp d10, d11, [sp, #32]
    stp d12, d13, [sp, #48]
    stp d14, d15, [sp, #64]
#ifdef __APPLE__
    bl _nath_pow
#else
    bl nath_pow
#endif
    ldp d8, d9, [sp, #16]
    ldp d10, d11, [sp, #32]
    ldp d12, d13, [sp, #48]
    ldp d14, d15, [sp, #64]
    ldp x29, x30, [sp], #80
    ret
#ifndef __APPLE__
.section .note.GNU-stack,"",%progbits
#endif
