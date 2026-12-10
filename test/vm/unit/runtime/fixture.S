// Copyright (C) 2025 Category Labs, Inc.
//
// This program is free software: you can redistribute it and/or modify
// it under the terms of the GNU General Public License as published by
// the Free Software Foundation, either version 3 of the License, or
// (at your option) any later version.
//
// This program is distributed in the hope that it will be useful,
// but WITHOUT ANY WARRANTY; without even the implied warranty of
// MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
// GNU General Public License for more details.
//
// You should have received a copy of the GNU General Public License
// along with this program.  If not, see <http://www.gnu.org/licenses/>.

// fixture.S
.text
.globl tests_trampoline
.type tests_trampoline, @function
.align 16
tests_trampoline:
    pushq %rbp
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    movq %rsp, (%rdi)      # save host stack pointer
    pushq %rbp             # 16-byte align the stack
    movq %rdx, %rdi        # move lambda ptr into rdi (first arg for call_closure)
    call *%rsi             # call call_closure (second arg)
    int3                   # This instruction should never be reached: call_closure is expected to exit via ctx->exit()

// void tests_call_with_registers(
//     void (*fn)(), TestRegisters const *in, TestRegisters *out)
// Loads every general register but rsp, and ymm0 to ymm15, from *in, calls fn
// with rsp 16-byte aligned, as JIT code does, and stores the same registers to
// *out.
.globl tests_call_with_registers
.type tests_call_with_registers, @function
.align 16
tests_call_with_registers:
    pushq %rbp
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    pushq %r15
    pushq %rdx             # out
    pushq %rdi             # fn
    subq $8, %rsp          # 16-byte align the stack for the call

    vmovdqu 128(%rsi), %ymm0
    vmovdqu 160(%rsi), %ymm1
    vmovdqu 192(%rsi), %ymm2
    vmovdqu 224(%rsi), %ymm3
    vmovdqu 256(%rsi), %ymm4
    vmovdqu 288(%rsi), %ymm5
    vmovdqu 320(%rsi), %ymm6
    vmovdqu 352(%rsi), %ymm7
    vmovdqu 384(%rsi), %ymm8
    vmovdqu 416(%rsi), %ymm9
    vmovdqu 448(%rsi), %ymm10
    vmovdqu 480(%rsi), %ymm11
    vmovdqu 512(%rsi), %ymm12
    vmovdqu 544(%rsi), %ymm13
    vmovdqu 576(%rsi), %ymm14
    vmovdqu 608(%rsi), %ymm15
    movq 0(%rsi), %rax
    movq 8(%rsi), %rcx
    movq 16(%rsi), %rdx
    movq 24(%rsi), %rbx
    movq 40(%rsi), %rbp
    movq 56(%rsi), %rdi
    movq 64(%rsi), %r8
    movq 72(%rsi), %r9
    movq 80(%rsi), %r10
    movq 88(%rsi), %r11
    movq 96(%rsi), %r12
    movq 104(%rsi), %r13
    movq 112(%rsi), %r14
    movq 120(%rsi), %r15
    movq 48(%rsi), %rsi    # the base, last

    call *8(%rsp)

    pushq %rax             # fn's rax
    movq 24(%rsp), %rax    # out
    movq %rcx, 8(%rax)
    movq %rdx, 16(%rax)
    movq %rbx, 24(%rax)
    movq %rbp, 40(%rax)
    movq %rsi, 48(%rax)
    movq %rdi, 56(%rax)
    movq %r8, 64(%rax)
    movq %r9, 72(%rax)
    movq %r10, 80(%rax)
    movq %r11, 88(%rax)
    movq %r12, 96(%rax)
    movq %r13, 104(%rax)
    movq %r14, 112(%rax)
    movq %r15, 120(%rax)
    vmovdqu %ymm0, 128(%rax)
    vmovdqu %ymm1, 160(%rax)
    vmovdqu %ymm2, 192(%rax)
    vmovdqu %ymm3, 224(%rax)
    vmovdqu %ymm4, 256(%rax)
    vmovdqu %ymm5, 288(%rax)
    vmovdqu %ymm6, 320(%rax)
    vmovdqu %ymm7, 352(%rax)
    vmovdqu %ymm8, 384(%rax)
    vmovdqu %ymm9, 416(%rax)
    vmovdqu %ymm10, 448(%rax)
    vmovdqu %ymm11, 480(%rax)
    vmovdqu %ymm12, 512(%rax)
    vmovdqu %ymm13, 544(%rax)
    vmovdqu %ymm14, 576(%rax)
    vmovdqu %ymm15, 608(%rax)
    popq %rcx              # fn's rax
    movq %rcx, 0(%rax)

    addq $24, %rsp         # padding, fn, out
    popq %r15
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    popq %rbp
    vzeroupper
    ret
.size tests_call_with_registers, .-tests_call_with_registers
