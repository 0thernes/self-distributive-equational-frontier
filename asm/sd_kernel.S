/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Alexander Stephen Donahue
 * Hand-written dual-ABI (Win64 / SysV AMD64) x86-64 assembly kernel:
 *   uint64_t sd_count_ld_asm(const uint8_t *tbl, uint64_t n);
 *
 * Counts exact left self-distributive triples (x, y, z) in [0, n)^3 where
 *   tbl[x*n + tbl[y*n + z]] == tbl[tbl[x*n + y]*n + tbl[x*n + z]].
 * Uses standard AT&T syntax for clang / gas on both Windows x64 and Linux x86-64.
 */
    .text
    .globl sd_count_ld_asm
#if !defined(_WIN32) && !defined(__APPLE__)
    .type sd_count_ld_asm, @function
#endif
sd_count_ld_asm:
    pushq   %rbx
    pushq   %rbp
    pushq   %r12
    pushq   %r13
    pushq   %r14
    pushq   %r15
#if defined(_WIN32)
    pushq   %rdi
    pushq   %rsi
    movq    %rcx, %r12          /* r12 = tbl */
    movq    %rdx, %r13          /* r13 = n */
#else
    movq    %rdi, %r12          /* r12 = tbl */
    movq    %rsi, %r13          /* r13 = n */
#endif
    xorq    %rax, %rax          /* rax = count = 0 */
    testq   %r13, %r13
    jz      .Ldone

    xorq    %r8, %r8            /* r8 = x = 0 */
    xorq    %r14, %r14          /* r14 = rx = x * n */
.Lloop_x:
    xorq    %r9, %r9            /* r9 = y = 0 */
    xorq    %r15, %r15          /* r15 = ry = y * n */
.Lloop_y:
    /* xy = tbl[rx + y], rxy = xy * n */
    leaq    (%r14, %r9), %rcx
    movzbq  (%r12, %rcx), %rbp
    imulq   %r13, %rbp          /* rbp = rxy = tbl[rx + y] * n */

    xorq    %r10, %r10          /* r10 = z = 0 */
.Lloop_z:
    /* yz = tbl[ry + z] */
    leaq    (%r15, %r10), %rcx
    movzbq  (%r12, %rcx), %rdx
    /* lhs = tbl[rx + yz] */
    addq    %r14, %rdx
    movzbq  (%r12, %rdx), %rbx

    /* xz = tbl[rx + z] */
    leaq    (%r14, %r10), %rcx
    movzbq  (%r12, %rcx), %rdx
    /* rhs = tbl[rxy + xz] */
    addq    %rbp, %rdx
    movzbq  (%r12, %rdx), %r11

    cmpq    %r11, %rbx
    jne     .Lnext_z
    incq    %rax
.Lnext_z:
    incq    %r10
    cmpq    %r13, %r10
    jb      .Lloop_z

    addq    %r13, %r15          /* ry += n */
    incq    %r9
    cmpq    %r13, %r9
    jb      .Lloop_y

    addq    %r13, %r14          /* rx += n */
    incq    %r8
    cmpq    %r13, %r8
    jb      .Lloop_x

.Ldone:
#if defined(_WIN32)
    popq    %rsi
    popq    %rdi
#endif
    popq    %r15
    popq    %r14
    popq    %r13
    popq    %r12
    popq    %rbp
    popq    %rbx
    ret
#if !defined(_WIN32) && !defined(__APPLE__)
    .size sd_count_ld_asm, .-sd_count_ld_asm
    .section .note.GNU-stack,"",@progbits
#endif
