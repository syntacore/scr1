// Included by the shared AHB/AXI testbench. All values are sampled before
// the active clock edge updates the EXU command and architectural PC.
`define SCR1_MON_PIPE i_top.i_core_top.i_pipe_top
`define SCR1_MON_EXU  `SCR1_MON_PIPE.i_pipe_exu
`define SCR1_MON_IFU  `SCR1_MON_PIPE.i_pipe_ifu
`define SCR1_MON_CSR  `SCR1_MON_PIPE.i_pipe_csr
if (1) begin : gen_perf_monitor
    longint unsigned ticks, retired, conditional, taken, backward_count, backward_taken;
    longint unsigned predictions, direction_errors, address_errors, direct_count, indirect_count;
    longint unsigned early_count, recoveries, ordinary_branches, system_count;
    longint unsigned requests, discarded, starvation, stalled, backpressure;
    longint unsigned cycle_start, instret_start;
    longint unsigned commit_hash, timing_hash;
    longint unsigned direct_redirects, indirect_redirects;
    longint unsigned direct_eligible, direct_predictions, direct_errors, direct_recoveries;
    longint unsigned recovery_start, completed, censored, latency_sum, active_cycles;
    longint unsigned predicted_recovery_cycles;
    logic [31:0] recovery_target;
    bit recovering, recovering_prediction, from_program_buffer;
    longint unsigned eligible, eligible_taken, eligible_btfnt_errors;

    always @(posedge `SCR1_MON_PIPE.clk) begin
        if (`SCR1_MON_EXU.exu_queue_en)
            from_program_buffer <= `SCR1_MON_IFU.hdu2ifu_pbuf_fetch_i;
    end
    int unsigned roi_start, roi_stop;
    bit marked, active, finished;
    string trace_path;
    int fd;

    wire retire = `SCR1_MON_EXU.exu2csr_instret_no_exc_o;
    wire [31:0] pc = `SCR1_MON_EXU.pc_curr_ff;
    wire branch = `SCR1_MON_EXU.exu_queue.branch_req;
    wire jump = `SCR1_MON_EXU.exu_queue.jump_req;
    wire indirect = `SCR1_MON_EXU.exu_queue.sum2_op == SCR1_SUM2_OP_REG_IMM;
    wire direct_jump = jump && !indirect;
    wire outcome = `SCR1_MON_EXU.branch_taken;
    wire [31:0] successor = `SCR1_MON_EXU.exu2csr_pc_next_o;
`ifdef SCR1_BPU_MODE
    wire pv = `SCR1_MON_EXU.exu_queue.pred.valid;
    wire pt = `SCR1_MON_EXU.exu_queue.pred.taken;
    wire [31:0] pn = `SCR1_MON_EXU.exu_queue.pred.next_pc;
    wire early = `SCR1_MON_IFU.pred_redirect;
    wire system_redirect = `SCR1_MON_EXU.system_redirect;
`else
    wire pv = 1'b0, pt = 1'b0, early = 1'b0;
    wire [31:0] pn = '0;
    wire system_redirect = `SCR1_MON_PIPE.new_pc_req &&
        (!(retire && (branch || jump)) || `SCR1_MON_EXU.exu2csr_take_irq_o);
`endif
    wire redirect = `SCR1_MON_PIPE.new_pc_req;
    wire start_recovery = redirect && retire && (branch || direct_jump) && !system_redirect;
    wire deliver = `SCR1_MON_PIPE.ifu2idu_vd && `SCR1_MON_PIPE.idu2ifu_rdy &&
                   !redirect && !`SCR1_MON_PIPE.stop_fetch;
    wire discard = `SCR1_MON_IFU.imem_resp_received &&
                   (`SCR1_MON_IFU.imem_resp_discard_req || `SCR1_MON_IFU.q_flush_req);
    wire gpr_write = `SCR1_MON_EXU.exu2mprf_w_req_o && |`SCR1_MON_EXU.exu2mprf_rd_addr_o;
    wire [31:0] wb = gpr_write ? `SCR1_MON_EXU.exu2mprf_rd_data_o : 0;
    wire [4:0] rd = gpr_write ? `SCR1_MON_EXU.exu2mprf_rd_addr_o : 0;
    wire store_req = `SCR1_MON_EXU.exu2dmem_req_o && `SCR1_MON_EXU.dmem2exu_req_ack_i &&
                     `SCR1_MON_EXU.exu2dmem_cmd_o == SCR1_MEM_CMD_WR;

    initial begin
        marked = $value$plusargs("roi_start=%h", roi_start);
        if (marked != $value$plusargs("roi_stop=%h", roi_stop)) $fatal(1, "Incomplete ROI");
        if ($value$plusargs("trace_events=%s", trace_path)) begin
            fd = $fopen(trace_path, "w");
            if (fd == 0) $fatal(1, "Cannot open retirement log");
        end
    end

    // Whole-test snapshots precede execution at SIM_EXIT. Marked regions
    // exclude both markers, including their clock edges.
    always @(posedge `SCR1_MON_PIPE.clk) begin
        if (!`SCR1_MON_PIPE.pipe_rst_n || (marked && retire && pc == roi_start)) begin
            if (marked && active) $fatal(1, "Interrupted or nested ROI");
            if (marked && finished && retire && pc == roi_start) $fatal(1, "Repeated ROI");
            active <= marked ? (`SCR1_MON_PIPE.pipe_rst_n && retire && pc == roi_start) : 1'b1;
            finished <= 0;
            direct_redirects <= 0;
            indirect_redirects <= 0;
            direct_eligible <= 0;
            direct_predictions <= 0;
            direct_errors <= 0;
            direct_recoveries <= 0;
            predicted_recovery_cycles <= 0;
            recovering <= 0;
            completed <= 0;
            censored <= 0;
            latency_sum <= 0;
            active_cycles <= 0;
            ticks <= 0;
            retired <= 0;
            conditional <= 0;
            eligible <= 0;
            eligible_taken <= 0;
            eligible_btfnt_errors <= 0;
            taken <= 0;
            backward_count <= 0;
            backward_taken <= 0;
            predictions <= 0;
            direction_errors <= 0;
            address_errors <= 0;
            direct_count <= 0;
            indirect_count <= 0;
            early_count <= 0;
            recoveries <= 0;
            ordinary_branches <= 0;
            system_count <= 0;
            requests <= 0;
            discarded <= 0;
            starvation <= 0;
            stalled <= 0;
            backpressure <= 0;
            commit_hash <= 0;
            timing_hash <= 0;
            cycle_start <= marked ? `SCR1_MON_CSR.csr_mcycle + 1 : 0;
            instret_start <= marked ? `SCR1_MON_CSR.csr_minstret + 1 : 0;
        end else if (active && (marked ? (retire && pc == roi_stop) : (pc == SCR1_SIM_EXIT_ADDR))) begin
            active <= 0;
            finished <= 1;
            $display("PERF_ELIGIBLE %0s %0d %0d %0d", test_file, eligible, eligible_taken, eligible_btfnt_errors);
            $display("PERF_DIRECT %0s %0d %0d %0d %0d %0d", test_file, direct_eligible,
                     direct_predictions, direct_errors, direct_recoveries, predicted_recovery_cycles);
            $display("PERF_BUS %0s %0d %0d %0d %0d %0d %0d %0d %0d %0d",
                     test_file, direct_redirects, indirect_redirects, completed,
                     censored + 64'(recovering), latency_sum, active_cycles, instret_start,
                     `SCR1_MON_CSR.csr_mcycle, `SCR1_MON_CSR.csr_minstret);
            $display("PERF %0s %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %0d %016h %016h",
                     test_file, ticks, retired, conditional, taken, backward_count, backward_taken,
                     predictions, direction_errors, address_errors, direct_count, indirect_count,
                     early_count, recoveries, ordinary_branches, system_count, requests, discarded,
                     starvation, stalled, backpressure, `SCR1_MON_CSR.csr_mcycle - cycle_start,
                     `SCR1_MON_CSR.csr_minstret - instret_start, cycle_start, commit_hash, timing_hash);
        end else if (active) begin
            if (recovering) begin
                active_cycles <= active_cycles + 1;
                predicted_recovery_cycles <= predicted_recovery_cycles + 64'(recovering_prediction);
                if (redirect || `SCR1_MON_PIPE.stop_fetch) begin
                    censored <= censored + 1;
                    recovering <= 0;
                end else if (deliver) begin
                    if (pc != recovery_target) $fatal(1, "Incorrect recovery PC");
                    completed <= completed + 1;
                    latency_sum <= latency_sum + (ticks - recovery_start);
                    recovering <= 0;
                end
            end
            if (start_recovery) begin
                recovering <= 1;
                recovering_prediction <= pv;
                recovery_start <= ticks;
                recovery_target <= `SCR1_MON_PIPE.new_pc;
            end
            if (retire && jump && redirect && !system_redirect) begin
                direct_redirects <= direct_redirects + 64'(!indirect && !pv);
                direct_recoveries <= direct_recoveries + 64'(!indirect && pv);
                indirect_redirects <= indirect_redirects + 64'(indirect);
            end
            ticks <= ticks + 1;
            retired <= retired + 64'(retire);
            requests <= requests + 64'(`SCR1_MON_IFU.imem_handshake_done);
            discarded <= discarded + 64'(discard);
            early_count <= early_count + 64'(early);
            system_count <= system_count + 64'(system_redirect);
            stalled <= stalled + 64'(`SCR1_MON_EXU.exu2pipe_exu_busy_o);
            starvation <= starvation + 64'(`SCR1_MON_IFU.ifu_fsm_fetch && !`SCR1_MON_PIPE.stop_fetch &&
                                            `SCR1_MON_PIPE.idu2ifu_rdy && !`SCR1_MON_PIPE.ifu2idu_vd);
            backpressure <= backpressure + 64'(`SCR1_MON_PIPE.ifu2idu_vd && !`SCR1_MON_PIPE.idu2ifu_rdy);
            if (fd != 0 && store_req)
                $fdisplay(fd, "S %08h %0d %08h", `SCR1_MON_EXU.exu2dmem_addr_o,
                          `SCR1_MON_EXU.exu2dmem_width_o, `SCR1_MON_EXU.exu2dmem_wdata_o);
            if (retire) begin
                commit_hash <= (commit_hash ^ {pc, wb} ^ 64'(rd)) * 64'h100000001b3;
                timing_hash <= (timing_hash ^ {pc, wb} ^ ticks) * 64'h100000001b3;
                if (fd != 0) $fdisplay(fd, "R %0d %08h %0d %0d %08h %0d %0d %08h %0d %08h",
                                  ticks, pc, branch, outcome, successor, pv, pt, pn, rd, wb);
                if (branch) begin
                    conditional <= conditional + 1;
                    eligible <= eligible + 64'(!from_program_buffer);
                    eligible_taken <= eligible_taken + 64'(!from_program_buffer && outcome);
                    eligible_btfnt_errors <= eligible_btfnt_errors +
                        64'(!from_program_buffer && (`SCR1_MON_EXU.exu_queue.imm[31] != outcome));
                    taken <= taken + 64'(outcome);
                    backward_count <= backward_count + 64'(`SCR1_MON_EXU.exu_queue.imm[31]);
                    backward_taken <= backward_taken + 64'(outcome && `SCR1_MON_EXU.exu_queue.imm[31]);
                    predictions <= predictions + 64'(pv);
                    direction_errors <= direction_errors + 64'(pv && pt != outcome);
                    address_errors <= address_errors + 64'(pv && pn != successor);
                    recoveries <= recoveries + 64'(!system_redirect && pv && `SCR1_MON_PIPE.new_pc_req);
                    ordinary_branches <= ordinary_branches + 64'(!system_redirect && !pv && `SCR1_MON_PIPE.new_pc_req);
                end
                if (direct_jump) begin
                    direct_count <= direct_count + 1;
                    direct_eligible <= direct_eligible + 64'(!from_program_buffer);
                    direct_predictions <= direct_predictions + 64'(pv);
                    direct_errors <= direct_errors + 64'(pv && pn != successor);
                    if (pv && !pt) $fatal(1, "Predicted direct jump must be Taken at %h", pc);
                end
                if (jump && indirect && pv) $fatal(1, "Unexpected indirect prediction at %h", pc);
                indirect_count <= indirect_count + 64'(jump && indirect);
            end
        end
    end
end
`undef SCR1_MON_PIPE
`undef SCR1_MON_EXU
`undef SCR1_MON_IFU
`undef SCR1_MON_CSR
