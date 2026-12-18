module counter (
    input  clk,
    input  rst,
    input  enable,
    output reg [7:0] count,
    output done
);
// 8-bit up counter; done goes high when count reaches 255
endmodule
