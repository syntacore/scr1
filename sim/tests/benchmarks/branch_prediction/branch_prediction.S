// External IMEM exercises outstanding transactions and split instruction fetches.
    .section .text.init
    .option norvc
    .org 0xc0
    j fail                      // Default trap vector
    .org 0x100
    .global _start, scr1_roi_start, scr1_roi_stop
_start:
    li a0, 1
    li s0, 4
    li s1, 0
    la s2, signature
    csrw mscratch, zero
scr1_roi_start:
    .option norelax
    nop
    .global straight_start, straight_stop
straight_start:
    nop
    .rept 12
    addi s1, s1, 1
    .endr
straight_stop:
    nop
    .balign 4
    .option rvc
    c.nop
loop:
    .option norvc
    addi s1, s1, 1              // RVI at PC mod 4 = 2
    addi s0, s0, -1
    .option rvc
site_loop:
    c.bnez s0, loop
site_forward_taken:
    c.beqz s0, next
    .2byte 0                    // Wrong-path illegal instruction
next:
    .option norvc
    bne s0, zero, 1f            // Direction mismatch, correct next PC
1:  beq s0, zero, 2f
    sw s1, (s2)
2:
site_forward_nt:
    bne s0, zero, poison        // Speculative target must have no side effects
site_backward_nt:
    beq s1, zero, 2b
    jal ra, subroutine
    fence.i
    j check
poison:
    sw s1, (s2)
    csrw mscratch, s1
    addi s1, s1, 31
    .word 0
subroutine:
    jalr zero, 0(ra)
check:
    lw t0, (s2)
    bnez t0, fail
    csrr t0, mscratch
    bnez t0, fail
    li t0, 16
    bne t0, s1, fail
    // A falsely predicted self-loop must recover to its fallthrough.
site_zero_nt:
    bne s1, t0, site_zero_nt
scr1_roi_stop:
    nop
    bne s0, zero, poison_csr
    bne s0, zero, poison_gpr
    bne s0, zero, poison_illegal
    csrr t0, mscratch
    bnez t0, fail
    li t0, 16
    bne t0, s1, fail
    li t0, 32
    li t1, 0
    li s0, 1
    .global alternating_start, alternating_stop
alternating_start:
    nop
4:  xori s0, s0, 1
site_alternating:
    beqz s0, 5f
    addi t1, t1, 1
5:  addi t0, t0, -1
    bnez t0, 4b
alternating_stop:
    nop
    li t2, 16
    bne t1, t2, fail
    li t0, 64
    li t1, 1
    li t2, 0xb400
    li t4, 0
    .global lfsr_start, lfsr_stop
lfsr_start:
    nop
6:  andi t3, t1, 1
    srli t1, t1, 1
site_lfsr:
    beqz t3, 7f
    xor t1, t1, t2
    addi t4, t4, 1
7:  addi t0, t0, -1
    bnez t0, 6b
lfsr_stop:
    nop
    li t2, 0xa43b
    bne t1, t2, fail
    li t0, 4
    .global nested_start, nested_stop
nested_start:
    nop
8:  li t1, 8
9:  addi t1, t1, -1
    bnez t1, 9b
    addi t0, t0, -1
    bnez t0, 8b
nested_stop:
    nop
    // Visit the same always-taken backward BEQ four times. The control
    // branch has a separate PC so its loop exit is counted independently.
    li t0, 4
    j backward_start
backward_target:
    addi t0, t0, -1
    beqz t0, backward_stop
    .global backward_start, backward_stop
    j site_backward_taken
backward_start:
    nop
site_backward_taken:
    beq zero, zero, backward_target
    j fail
backward_stop:
    nop
    // Keep both return addresses live across the nested direct calls.
    la s3, jump_leaf
    .global jumps_start, jumps_stop
jumps_start:
    nop
    jal t1, jump_next
jump_next:
    la t0, jump_next
    bne t1, t0, fail
    jal t2, jump_outer
jump_return:
    la t0, jump_return
    bne t2, t0, fail
    .option rvc
    c.jalr s3
jump_indirect_return:
    .option norvc
    la t0, jump_indirect_return
    bne ra, t0, fail
    .option rvc
    c.j jumps_stop
    .2byte 0
jump_leaf:
    c.jr ra
jump_outer:
    c.jal jump_leaf
jump_inner_return:
    .option norvc
    la t0, jump_inner_return
    bne ra, t0, fail
    jalr zero, 0(t2)
jumps_stop:
    nop
    li a0, 0
fail:
    j SIM_EXIT
poison_csr:
    csrw mscratch, s1
    j fail
poison_gpr:
    addi s1, s1, 31
    j fail
poison_illegal:
    .word 0
    .section .data
    .balign 4
signature:
    .word 0
