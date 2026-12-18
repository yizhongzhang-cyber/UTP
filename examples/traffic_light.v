// Simple traffic-light controller: two states driven by a timer input.
module traffic_light (
    input wire clk,
    input wire req_walk,
    output reg light_green,
    output reg light_red
);
    // Green until walk requested, then red for one cycle, then green again.
endmodule
