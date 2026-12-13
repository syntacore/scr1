module scr1_bpu_tb;
    bit valid = 1, error;
    logic [31:0] instr, pc;
    logic [2:0] pv, pt;
    logic [31:0] pn[3], ft[3];

    for (genvar n = 0; n < 3; n++) begin : gen_policy
        scr1_pipe_bpu #(.MODE(n == 0 ? 0 : 1), .RVC(n != 2)) dut (
            .instr_valid_i(valid), .instr_error_i(error), .instr_i(instr), .pc_i(pc),
            .pred_valid_o(pv[n]), .pred_taken_o(pt[n]), .pred_next_pc_o(pn[n]), .fallthrough_o(ft[n])
        );
    end

    task automatic check(bit legal, bit compressed, int offset);
        logic expect_valid;
        logic [31:0] target, sequential;
        #1;
        target = pc + offset;
        for (int n = 0; n < 3; n++) begin
            sequential = pc + ((n != 2 && instr[1:0] != 3) ? 2 : 4);
            expect_valid = valid && !error && legal && n != 0 &&
                           (n != 2 || (!compressed && target[1:0] == 0));
            if ({pv[n], pt[n], pn[n], ft[n]} !==
                {expect_valid, expect_valid, (expect_valid ? target : sequential), sequential})
                $fatal(1, "mode=%d pc=%h instr=%h offset=%d", n, pc, instr, offset);
        end
    endtask

    initial begin
        for (int base = 0; base < 3; base++) begin
            case (base)
                0: pc = 0;
                1: pc = 32'h1102;
                2: pc = 32'hffff_fffc;
            endcase
            for (int f = 0; f < 8; f++) begin
                for (int d = -4096; d <= 4094; d += 2) begin
                    instr = {d[12], d[10:5], 5'd17, 5'd3, f[2:0], d[4:1], d[11], 7'h63};
                    check(f != 2 && f != 3, 0, d);
                end
                for (int d = -256; d <= 254; d += 2) begin
                    instr = {16'hc0de, f[2:0], d[8], d[4:3], 3'b100, d[7:6], d[2:1], d[5], 2'b01};
                    check(f == 6 || f == 7, 1, d);
                end
            end
        end
        instr = 32'hc001; valid = 0; check(1, 1, 0);
        instr = 32'h0063; valid = 1; error = 1; check(1, 0, 0);
        error = 0;
        instr = 32'h006f; check(0, 0, 0);
        instr = 32'h0067; check(0, 0, 0);
        instr = 32'hd002; check(0, 1, 0);
        $display("PASS BPU decode, displacements, alignment, OFF, invalid and error");
        $finish;
    end
endmodule
