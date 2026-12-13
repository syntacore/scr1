`include "scr1_memif.svh"
`include "scr1_arch_types.svh"

module scr1_bpu_ifu_tb;
    localparam bit TEST_JAL = `SCR1_BPU_MODE == SCR1_BPU_BTFNT_JAL;
    localparam logic [31:0] FIRST_INSTR = TEST_JAL ? 32'h00a000ef : 32'h00000563; // +10
    localparam logic [31:0] SPLIT_INSTR = TEST_JAL ? 32'h0080006f : 32'h00000463; // +8
    bit clk, rst_n, ack, redirect, ready, stop, pbuf;
    logic [31:0] new_pc, addr, data, instr;
    type_scr1_mem_resp_e resp;
    type_scr1_prediction_s pred;
    logic req, valid, error;

    scr1_pipe_ifu dut (
        .rst_n, .clk, .pipe2ifu_stop_fetch_i(stop),
        .imem2ifu_req_ack_i(ack), .ifu2imem_req_o(req), .ifu2imem_cmd_o(),
        .ifu2imem_addr_o(addr), .imem2ifu_rdata_i(data), .imem2ifu_resp_i(resp),
        .exu2ifu_pc_new_req_i(redirect), .exu2ifu_pc_new_i(new_pc),
        .hdu2ifu_pbuf_fetch_i(pbuf), .ifu2hdu_pbuf_rdy_o(),
        .hdu2ifu_pbuf_vd_i(pbuf), .hdu2ifu_pbuf_err_i(1'b0),
        .hdu2ifu_pbuf_instr_i(FIRST_INSTR), .idu2ifu_rdy_i(ready),
        .ifu2idu_pred_o(pred), .ifu2idu_instr_o(instr), .ifu2idu_vd_o(valid),
        .ifu2idu_imem_err_o(error), .ifu2idu_err_rvi_hi_o()
    );

    task automatic tick;
        #2; clk = 1; #2; clk = 0; #1;
    endtask
    task automatic expect_req(int unsigned word_addr);
        #1;
        if (!req || addr != word_addr) $fatal(1, "request=%b addr=%h expected=%h", req, addr, word_addr);
    endtask

    initial begin
        resp = SCR1_MEM_RESP_NOTRDY;
        tick();
        rst_n = 1; ack = 1; redirect = 1; new_pc = 'h200;
        expect_req('h200); tick();
        redirect = 0;
        expect_req('h204); tick();
        resp = SCR1_MEM_RESP_RDY_OK; data = FIRST_INSTR;
        tick();
        resp = SCR1_MEM_RESP_NOTRDY;
        repeat (3) begin
            #1;
            if (!valid || !pred.valid || pred.next_pc != 'h20a || dut.pred_redirect) $fatal;
            tick();
        end

        // Accept branch and target request, simultaneously retire a stale error.
        ready = 1; resp = SCR1_MEM_RESP_RDY_ER;
        expect_req('h208);
        if (!dut.pred_redirect || !dut.instr_accept) $fatal;
        tick();
        resp = SCR1_MEM_RESP_NOTRDY;
        expect_req('h20c); tick();
        // Another redirect before either target response. Both become stale.
        redirect = 1; new_pc = 'h302;
        expect_req('h300); tick();
        redirect = 0; resp = SCR1_MEM_RESP_RDY_ER;
        #1;
        if (dut.q_wr_en || dut.ifu_stop_req || valid) $fatal;
        tick();
        resp = SCR1_MEM_RESP_RDY_OK; data = 'hffffffff;
        #1;
        if (dut.q_wr_en || valid) $fatal;
        tick();

        // Correct response starts a split instruction at 0x302.
        data = {SPLIT_INSTR[15:0], 16'hffff}; tick();
        data = {16'h0001, SPLIT_INSTR[31:16]}; tick();
        #1;
        if (!valid || error || instr != SPLIT_INSTR || !pred.valid || pred.next_pc != 'h30a) $fatal;
        // An older redirect overrides the prediction offered by this instruction.
        redirect = 1; new_pc = 'h400; expect_req('h400);
        if (dut.pred_redirect) $fatal;
        tick();
        redirect = 0; resp = SCR1_MEM_RESP_NOTRDY;
        stop = 1; pbuf = 1;
        #1;
        if (!valid || pred.valid || dut.pred_redirect) $fatal;
        tick();
        pbuf = 0; tick();
        if (dut.fetch_instr_pc != 'h400) $fatal;
        stop = 0; redirect = 1; new_pc = 'h542;
        expect_req('h540); tick();
        if (dut.fetch_instr_pc != 'h542) $fatal;
        $display("PASS stalled branch, overlapping redirects, stale OK/error, split RVI and debug resume");
        $finish;
    end
endmodule
