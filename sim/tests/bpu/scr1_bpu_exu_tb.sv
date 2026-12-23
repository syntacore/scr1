`include "scr1_riscv_isa_decoding.svh"
`include "scr1_memif.svh"

// Present the same younger GPR-writing command on every resolution edge.
// Exercise debug/CSR inputs at the exact cycle a branch resolves.
module scr1_bpu_exu_tb;
    bit clk, rst_n, issue, irq, breakpoint, debug_resume;
    logic [31:0] rs2, curr, redirect_pc;
    logic redirect, retire, write_gpr;
    type_scr1_exu_cmd_s cmd;

    // Unused observation ports are deliberately open in this unit fixture.
    /* verilator lint_off PINMISSING */
    scr1_pipe_exu dut (
        .rst_n, .clk,
        .idu2exu_req_i(issue), .idu2exu_cmd_i(cmd),
        .idu2exu_use_rs1_i(1'b1), .idu2exu_use_rs2_i(1'b1),
        .idu2exu_use_rd_i(1'b1), .idu2exu_use_imm_i(1'b1),
        .mprf2exu_rs1_data_i('0), .mprf2exu_rs2_data_i(rs2), .exu2mprf_w_req_o(write_gpr),
        .csr2exu_r_data_i('0), .csr2exu_rw_exc_i(1'b0), .csr2exu_new_pc_i(32'h880),
        .csr2exu_irq_i(irq), .csr2exu_ip_ie_i(irq), .csr2exu_mstatus_mie_up_i(1'b0),
        .dmem2exu_req_ack_i(1'b0), .dmem2exu_rdata_i('0), .dmem2exu_resp_i(SCR1_MEM_RESP_NOTRDY),
        .hdu2exu_no_commit_i(1'b0), .hdu2exu_irq_dsbl_i(1'b0), .hdu2exu_pc_advmt_dsbl_i(1'b0),
        .hdu2exu_dmode_sstep_en_i(1'b0), .hdu2exu_pbuf_fetch_i(1'b0), .hdu2exu_dbg_halted_i(1'b0),
        .hdu2exu_dbg_run2halt_i(1'b0), .hdu2exu_dbg_halt2run_i(debug_resume),
        .hdu2exu_dbg_run_start_i(debug_resume), .hdu2exu_dbg_new_pc_i(32'h882),
        .tdu2exu_ibrkpt_match_i('0), .tdu2exu_ibrkpt_exc_req_i(breakpoint),
        .tdu2lsu_ibrkpt_exc_req_i(1'b0), .tdu2lsu_dbrkpt_match_i('0), .tdu2lsu_dbrkpt_exc_req_i(1'b0),
        .exu2pipe_pc_curr_o(curr), .exu2ifu_pc_new_req_o(redirect), .exu2ifu_pc_new_o(redirect_pc),
        .exu2csr_instret_no_exc_o(retire)
    );
    /* verilator lint_on PINMISSING */

    task automatic tick;
        #2; clk = 1; #2; clk = 0; #1;
    endtask

    task automatic check_btfnt(int offset, bit taken);
        logic [31:0] predicted_pc, actual_pc;
        predicted_pc = curr + (offset < 0 ? offset : 4);
        actual_pc = curr + (taken ? offset : 4);
        cmd = '0;
        cmd.branch_req = 1;
        cmd.ialu_cmd = SCR1_IALU_CMD_SUB_EQ;
        cmd.ialu_op = SCR1_IALU_OP_REG_REG;
        cmd.sum2_op = SCR1_SUM2_OP_PC_IMM;
        cmd.imm = offset;
        cmd.pred.valid = 1;
        cmd.pred.taken = offset < 0;
        cmd.pred.next_pc = predicted_pc;
`ifdef SCR1_TRGT_SIMULATION
        cmd.pred.instr_pc = curr;
`endif
        rs2 = taken ? 0 : 1;
        issue = 1;
        tick();
        cmd = '0;
        cmd.rd_addr = 5'd5;
        cmd.rd_wb_sel = SCR1_RD_WB_IMM;
        #1;
        if (!retire || redirect != (actual_pc != predicted_pc) ||
            (redirect && redirect_pc != actual_pc)) $fatal(1, "BTFNT offset=%d taken=%b", offset, taken);
        tick();
        if (curr != actual_pc || write_gpr != (actual_pc == predicted_pc)) $fatal(1, "BTFNT younger command");
        issue = 0;
        tick();
    endtask
    task automatic check_jump(bit indirect, bit compressed, bit wrong_pc, bit take_irq);
        logic [31:0] link, target, resolved;
        bit flush;
        link = curr + (compressed ? 2 : 4);
        target = indirect ? 32'h382 : curr + 10;
        resolved = take_irq ? 32'h880 : target;
        flush = indirect || wrong_pc || take_irq;
        cmd = '0;
        cmd.jump_req = 1;
        cmd.instr_rvc = compressed;
        cmd.imm = indirect ? target : 10;
        cmd.sum2_op = indirect ? SCR1_SUM2_OP_REG_IMM : SCR1_SUM2_OP_PC_IMM;
        cmd.rd_addr = compressed ? 1 : 5;
        cmd.rd_wb_sel = SCR1_RD_WB_INC_PC;
        cmd.pred.valid = !indirect;
        cmd.pred.taken = !indirect;
        cmd.pred.next_pc = wrong_pc ? link : target;
`ifdef SCR1_TRGT_SIMULATION
        cmd.pred.instr_pc = curr;
`endif
        issue = 1;
        tick();
        irq = take_irq;
        cmd = '0;
        cmd.rd_addr = 6;
        cmd.rd_wb_sel = SCR1_RD_WB_IMM;
        #1;
        if (!retire || !write_gpr || dut.exu2mprf_rd_data_o != link ||
            dut.exu2mprf_rd_addr_o != (compressed ? 1 : 5) || dut.exu2csr_pc_next_o != target ||
            redirect != flush || (flush && redirect_pc != resolved)) $fatal(1, "Jump resolution");
        tick();
        if (curr != resolved || write_gpr == flush) $fatal(1, "Younger command after jump");
        irq = 0;
        issue = 0;
        tick();
    endtask

    initial begin
        logic [31:0] expected_pc;
        tick();
        rst_n = 1;
        repeat (5) tick();
        for (int scenario = 0; scenario < 5; scenario++) begin
            cmd = '0;
            cmd.branch_req = 1;
            cmd.ialu_cmd = SCR1_IALU_CMD_SUB_EQ;
            cmd.ialu_op = SCR1_IALU_OP_REG_REG;
            cmd.sum2_op = SCR1_SUM2_OP_PC_IMM;
            cmd.imm = 8;
            cmd.pred.valid = 1; cmd.pred.taken = 1; cmd.pred.next_pc = curr + 8;
`ifdef SCR1_TRGT_SIMULATION
            cmd.pred.instr_pc = curr;
`endif
            issue = 1;
            tick();
            rs2 = (scenario == 1 || scenario == 2) ? 1 : 0;
            irq = scenario == 2;
            breakpoint = scenario == 3;
            debug_resume = scenario == 4;
            cmd = '0;
            cmd.rd_addr = 5'd5;
            cmd.rd_wb_sel = SCR1_RD_WB_IMM;
            #1;
            case (scenario)
                0: expected_pc = curr + 8; // Correct target, accept younger instruction
                1: expected_pc = curr + 4; // Incorrect Taken
                2, 3: expected_pc = 'h880; // IRQ with wrong PC, breakpoint with correct prediction
                4: expected_pc = 'h882;    // Debug restart
            endcase
            if (retire != !breakpoint || redirect != (scenario != 0) ||
                (redirect && redirect_pc != expected_pc)) $fatal(1, "Resolution %d", scenario);
            tick();
            irq = 0; breakpoint = 0; debug_resume = 0; issue = 0;
            #1;
            if (curr != expected_pc || write_gpr != (scenario == 0)) $fatal(1, "Younger command %d", scenario);
            tick();
        end
        // A taken zero-displacement branch can retire repeatedly at the same PC.
        // Change the operand so the last instance exits to its fallthrough.
        cmd = '0;
        cmd.branch_req = 1;
        cmd.ialu_cmd = SCR1_IALU_CMD_SUB_EQ;
        cmd.ialu_op = SCR1_IALU_OP_REG_REG;
        cmd.sum2_op = SCR1_SUM2_OP_PC_IMM;
        cmd.pred.valid = 1;
        cmd.pred.taken = 1;
        cmd.pred.next_pc = curr;
`ifdef SCR1_TRGT_SIMULATION
        cmd.pred.instr_pc = curr;
`endif
        issue = 1;
        rs2 = 0;
        expected_pc = curr;
        tick();
        repeat (3) begin
            if (!retire || redirect || curr != expected_pc) $fatal(1, "Taken self-loop");
            tick();
        end
        rs2 = 1;
        #1;
        if (!retire || !redirect || redirect_pc != expected_pc + 4) $fatal(1, "Self-loop exit");
        tick();
        if (curr != expected_pc + 4 || dut.exu_queue_vd) $fatal;
        for (int t = 0; t <= 1; t++) begin
            check_btfnt(-8, t == 1);
            check_btfnt(8, t == 1);
            check_btfnt(0, t == 1);
            check_btfnt(4, t == 1); // target == fallthrough
        end
        check_jump(0, 0, 0, 0);
        check_jump(0, 1, 0, 0);
        check_jump(0, 0, 1, 0);
        check_jump(0, 1, 0, 1);
        check_jump(1, 0, 0, 0);
        $display("PASS branch and jump resolution, link, IRQ, breakpoint, debug priority and self-loop");
        $finish;
    end
endmodule
