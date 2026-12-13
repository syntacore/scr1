module scr1_bpu_tb;
    bit valid = 1, error;
    logic [31:0] instr, pc;
    logic pv[4][2], pt[4][2];
    logic [31:0] pn[4][2], ft[4][2];

    for (genvar n = 0; n < 4; n++) begin : gen_policy
        for (genvar c = 0; c < 2; c++) begin : gen_rvc
            scr1_pipe_bpu #(.MODE(n), .RVC(c == 1)) dut (
                .instr_valid_i(valid), .instr_error_i(error), .instr_i(instr), .pc_i(pc),
                .pred_valid_o(pv[n][c]), .pred_taken_o(pt[n][c]), .pred_next_pc_o(pn[n][c]), .fallthrough_o(ft[n][c])
            );
        end
    end

    task automatic check(bit legal, bit compressed, int offset, bit direct = 0);
        logic expect_valid, expect_taken;
        logic [31:0] target, sequential;
        #1;
        target = pc + offset;
        foreach (pv[n,c]) begin
            sequential = pc + ((c == 1 && instr[1:0] != 3) ? 2 : 4);
            expect_valid = valid && !error && legal && (direct ? n == 3 : n != 0) &&
                           (c == 1 || (!compressed && target[1:0] == 0));
            expect_taken = expect_valid && (direct || n == 1 || offset < 0);
            if ({pv[n][c], pt[n][c], pn[n][c], ft[n][c]} !==
                {expect_valid, expect_taken, (expect_taken ? target : sequential), sequential})
                $fatal(1, "mode=%d RVC=%d pc=%h instr=%h offset=%d", n, c, pc, instr, offset);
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
                    if (f != 1 && f != 5) check(f == 6 || f == 7, 1, d);
                end
            end
            for (int d = -1048576; d <= 1048574; d += 2) begin
                instr = {d[20], d[10:1], d[11], d[19:12], d[5:1], 7'h6f};
                check(1, 0, d, 1);
            end
            for (int f = 1; f <= 5; f += 4) begin
                for (int d = -2048; d <= 2046; d += 2) begin
                    instr = {16'hc0de, f[2:0], d[11], d[4], d[9:8], d[10], d[6],
                             d[7], d[3:1], d[5], 2'b01};
                    check(1, 1, d, 1);
                end
            end
        end
        instr = 32'hc001; valid = 0; check(1, 1, 0);
        instr = 32'h0063; valid = 1; error = 1; check(1, 0, 0);
        error = 0;
        instr = 32'h006f; valid = 0; check(1, 0, 0, 1);
        instr = 32'ha001; valid = 1; error = 1; check(1, 1, 0, 1);
        error = 0;
        instr = 32'h0067; check(0, 0, 0);
        instr = 32'h8082; check(0, 1, 0); // C.JR
        instr = 32'h9082; check(0, 1, 0); // C.JALR
        instr = 32'hd002; check(0, 1, 0);
        $display("PASS all policies, B/CB/J/CJ offsets, alignment, invalid and error");
        $finish;
    end
endmodule
