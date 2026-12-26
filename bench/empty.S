.text
.p2align 2
#ifdef __APPLE__
.globl _bench_empty
_bench_empty:
#else
.globl bench_empty
bench_empty:
#endif
    ret
#ifndef __APPLE__
.section .note.GNU-stack,"",%progbits
#endif
