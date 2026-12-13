/// Static direction prediction on the assembled IFU instruction.
`include "scr1_arch_description.svh"

module scr1_pipe_bpu #(
    parameter int MODE = 0,
`ifdef SCR1_RVC_EXT
    parameter bit RVC = 1'b1
`else
    parameter bit RVC = 1'b0
`endif
) (
    input  logic        instr_valid_i,
    input  logic        instr_error_i,
    input  logic [31:0] instr_i,
    input  logic [31:0] pc_i,
    output logic        pred_valid_o,
    output logic        pred_taken_o,
    output logic [31:0] pred_next_pc_o,
    output logic [31:0] fallthrough_o
);

localparam int MODE_AT = 1, MODE_BTFNT = 2;
logic        compressed, branch_rvi, branch_rvc;
logic [31:0] displacement, target;

assign compressed = RVC && instr_i[1:0] != 2'b11;
assign fallthrough_o = pc_i + (compressed ? 32'd2 : 32'd4);
assign branch_rvi = instr_i[6:0] == 7'b1100011 && instr_i[14:13] != 2'b01;
assign branch_rvc = RVC && instr_i[1:0] == 2'b01 && instr_i[15:14] == 2'b11;
assign displacement = compressed
    ? {{24{instr_i[12]}}, instr_i[6:5], instr_i[2], instr_i[11:10], instr_i[4:3], 1'b0}
    : {{20{instr_i[31]}}, instr_i[7], instr_i[30:25], instr_i[11:8], 1'b0};
assign target = pc_i + displacement;

assign pred_valid_o = (MODE == MODE_AT || MODE == MODE_BTFNT) && instr_valid_i && !instr_error_i &&
                      (branch_rvi || branch_rvc) && (RVC || target[1:0] == 2'b00);
assign pred_taken_o = pred_valid_o && (MODE == MODE_AT || displacement[31]);
assign pred_next_pc_o = pred_taken_o ? target : fallthrough_o;

endmodule : scr1_pipe_bpu
