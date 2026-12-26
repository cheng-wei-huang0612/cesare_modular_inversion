// SPDX-License-Identifier: MIT
// Check SP, X19-X29 and the low 64 bits of V8-V15 across a real call.
#ifdef __APPLE__
#define JOIN_(a,b) a##b
#define JOIN(a,b) JOIN_(a,b)
#define ENTRY(n) JOIN(_,n)
#else
#define ENTRY(n) n
#endif
.text
.p2align 2
.globl ENTRY(check_abi)
ENTRY(check_abi):
    stp x29, x30, [sp, #-160]!
    mov x29, sp
    stp x19, x20, [sp, #16]
    stp x21, x22, [sp, #32]
    stp x23, x24, [sp, #48]
    stp x25, x26, [sp, #64]
    stp x27, x28, [sp, #80]
    stp d8, d9, [sp, #96]
    stp d10, d11, [sp, #112]
    stp d12, d13, [sp, #128]
    stp d14, d15, [sp, #144]

    .irp r,19,20,21,22,23,24,25,26,27,28
    mov x\r, #\r
    movk x\r, #0xfedc, lsl #48
    .endr
    .irp r,8,9,10,11,12,13,14,15
    mov x9, #\r
    movk x9, #0xabcd, lsl #48
    fmov d\r, x9
    .endr
    bl ENTRY(INVERT)

    mov w0, #1
    cmp sp, x29
    b.ne 1f
    .irp r,19,20,21,22,23,24,25,26,27,28
    mov x9, #\r
    movk x9, #0xfedc, lsl #48
    cmp x\r, x9
    b.ne 1f
    .endr
    .irp r,8,9,10,11,12,13,14,15
    mov x9, #\r
    movk x9, #0xabcd, lsl #48
    fmov x10, d\r
    cmp x10, x9
    b.ne 1f
    .endr
    mov w0, #0
1:
    ldp x19, x20, [sp, #16]
    ldp x21, x22, [sp, #32]
    ldp x23, x24, [sp, #48]
    ldp x25, x26, [sp, #64]
    ldp x27, x28, [sp, #80]
    ldp d8, d9, [sp, #96]
    ldp d10, d11, [sp, #112]
    ldp d12, d13, [sp, #128]
    ldp d14, d15, [sp, #144]
    ldp x29, x30, [sp], #160
    ret
#ifndef __APPLE__
.section .note.GNU-stack,"",%progbits
#endif
