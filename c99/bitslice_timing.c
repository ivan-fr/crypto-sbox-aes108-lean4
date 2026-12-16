/*
 * Strict C99 64-Way Bitsliced S-Box Throughput Benchmark
 *
 * Build: gcc -std=c99 -O3 -Wall -Wextra -Werror -o c99/bitslice_timing c99/bitslice_timing.c
 * Run:   ./c99/bitslice_timing
 *
 * Benchmarks native 64-way uint64_t bitsliced combinational implementations
 * of the 6 flagship circuits (AES-108, AES-109, AES-126, Dillon-44, FIDES-45,
 * OpenButterfly-41). Every kernel is exhaustively self-verified on all 2^n
 * inputs before timing.
 */

#define _POSIX_C_SOURCE 199309L

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static void bs_aes108(const uint64_t in[8], uint64_t out[8]) {
    uint64_t w0 = in[0];
    uint64_t w1 = in[1];
    uint64_t w2 = in[2];
    uint64_t w3 = in[3];
    uint64_t w4 = in[4];
    uint64_t w5 = in[5];
    uint64_t w6 = in[6];
    uint64_t w7 = in[7];
    uint64_t w8 = w1 ^ w3;
    uint64_t w9 = w4 ^ w7;
    uint64_t w10 = w8 ^ w9;
    uint64_t w11 = w5 ^ w9;
    uint64_t w12 = w2 ^ w11;
    uint64_t w13 = w0 ^ w10;
    uint64_t w14 = w6 ^ w10;
    uint64_t w15 = w5 ^ w14;
    uint64_t w16 = w12 ^ w15;
    uint64_t w17 = w0 ^ w16;
    uint64_t w18 = w1 ^ w17;
    uint64_t w19 = w7 ^ w18;
    uint64_t w20 = w11 ^ w18;
    uint64_t w21 = w14 ^ w19;
    uint64_t w22 = w10 ^ w12;
    uint64_t w23 = w13 ^ w15;
    uint64_t w24 = w14 ^ w20;
    uint64_t w25 = w7 ^ w24;
    uint64_t w26 = w7 & w13;
    uint64_t w27 = w19 & w0;
    uint64_t w28 = w18 & w10;
    uint64_t w29 = w25 & w23;
    uint64_t w30 = w21 & w17;
    uint64_t w31 = w11 & w22;
    uint64_t w32 = w24 & w15;
    uint64_t w33 = w14 & w16;
    uint64_t w34 = w20 & w12;
    uint64_t w35 = w2 ^ w9;
    uint64_t w36 = w33 ^ w35;
    uint64_t w37 = w32 ^ w36;
    uint64_t w38 = w30 ^ w31;
    uint64_t w39 = w37 ^ w38;
    uint64_t w40 = w0 ^ w37;
    uint64_t w41 = w1 ^ w6;
    uint64_t w42 = w28 ^ w41;
    uint64_t w43 = w27 ^ w42;
    uint64_t w44 = w40 ^ w43;
    uint64_t w45 = w39 & w44;
    uint64_t w46 = w19 ^ w36;
    uint64_t w47 = w34 ^ w46;
    uint64_t w48 = w29 ^ w47;
    uint64_t w49 = w4 ^ w31;
    uint64_t w50 = w48 ^ w49;
    uint64_t w51 = w26 ^ w42;
    uint64_t w52 = w47 ^ w51;
    uint64_t w53 = w44 ^ w52;
    uint64_t w54 = w45 ^ w53;
    uint64_t w55 = w39 ^ w50;
    uint64_t w56 = w45 ^ w55;
    uint64_t w57 = w52 & w56;
    uint64_t w58 = w50 & w54;
    uint64_t w59 = w45 ^ w50;
    uint64_t w60 = w45 ^ w57;
    uint64_t w61 = w44 ^ w57;
    uint64_t w62 = w55 ^ w58;
    uint64_t w63 = w53 ^ w57;
    uint64_t w64 = w62 ^ w63;
    uint64_t w65 = w53 & w60;
    uint64_t w66 = w59 & w61;
    uint64_t w67 = w62 & w13;
    uint64_t w68 = w62 & w7;
    uint64_t w69 = w63 & w23;
    uint64_t w70 = w63 & w25;
    uint64_t w71 = w64 & w15;
    uint64_t w72 = w64 & w24;
    uint64_t w73 = w39 ^ w66;
    uint64_t w74 = w44 ^ w65;
    uint64_t w75 = w63 ^ w74;
    uint64_t w76 = w62 ^ w73;
    uint64_t w77 = w73 ^ w74;
    uint64_t w78 = w64 ^ w77;
    uint64_t w79 = w73 & w0;
    uint64_t w80 = w73 & w19;
    uint64_t w81 = w76 & w10;
    uint64_t w82 = w76 & w18;
    uint64_t w83 = w74 & w17;
    uint64_t w84 = w74 & w21;
    uint64_t w85 = w75 & w22;
    uint64_t w86 = w75 & w11;
    uint64_t w87 = w77 & w16;
    uint64_t w88 = w77 & w14;
    uint64_t w89 = w78 & w12;
    uint64_t w90 = w78 & w20;
    uint64_t w91 = w88 ^ w90;
    uint64_t w92 = w68 ^ w91;
    uint64_t w93 = w82 ^ w92;
    uint64_t w94 = w79 ^ w81;
    uint64_t w95 = w83 ^ w94;
    uint64_t w96 = w85 ^ w95;
    uint64_t w97 = w93 ^ w96;
    uint64_t w98 = w71 ^ w93;
    uint64_t w99 = w87 ^ w98;
    uint64_t w100 = w94 ^ w99;
    uint64_t w101 = w70 ^ w86;
    uint64_t w102 = ~(w91 ^ w101);
    uint64_t w103 = w96 ^ w102;
    uint64_t w104 = w84 ^ w86;
    uint64_t w105 = w69 ^ w83;
    uint64_t w106 = w80 ^ w104;
    uint64_t w107 = w92 ^ w106;
    uint64_t w108 = w98 ^ w105;
    uint64_t w109 = ~(w89 ^ w108);
    uint64_t w110 = w67 ^ w105;
    uint64_t w111 = w81 ^ w110;
    uint64_t w112 = w99 ^ w111;
    uint64_t w113 = w72 ^ w104;
    uint64_t w114 = w96 ^ w113;
    uint64_t w115 = ~(w88 ^ w114);
    out[0] = w103;
    out[1] = w102;
    out[2] = w107;
    out[3] = w112;
    out[4] = w97;
    out[5] = w115;
    out[6] = w109;
    out[7] = w100;
}
static void bs_aes109(const uint64_t in[8], uint64_t out[8]) {
    uint64_t w0 = in[0];
    uint64_t w1 = in[1];
    uint64_t w2 = in[2];
    uint64_t w3 = in[3];
    uint64_t w4 = in[4];
    uint64_t w5 = in[5];
    uint64_t w6 = in[6];
    uint64_t w7 = in[7];
    uint64_t w8 = w2 ^ w5;
    uint64_t w9 = w1 ^ w8;
    uint64_t w10 = w0 ^ w9;
    uint64_t w11 = w6 ^ w9;
    uint64_t w12 = w4 ^ w8;
    uint64_t w13 = w10 ^ w12;
    uint64_t w14 = w11 ^ w13;
    uint64_t w15 = w3 ^ w14;
    uint64_t w16 = w7 ^ w15;
    uint64_t w17 = w4 ^ w16;
    uint64_t w18 = w5 ^ w17;
    uint64_t w19 = w9 ^ w17;
    uint64_t w20 = w10 ^ w18;
    uint64_t w21 = w10 ^ w16;
    uint64_t w22 = w8 ^ w21;
    uint64_t w23 = w6 ^ w22;
    uint64_t w24 = w7 ^ w18;
    uint64_t w25 = w15 ^ w20;
    uint64_t w26 = w6 & w24;
    uint64_t w27 = w9 & w18;
    uint64_t w28 = w11 & w7;
    uint64_t w29 = w22 & w21;
    uint64_t w30 = w17 & w10;
    uint64_t w31 = w13 & w16;
    uint64_t w32 = w23 & w25;
    uint64_t w33 = w19 & w20;
    uint64_t w34 = w14 & w15;
    uint64_t w35 = w33 ^ w34;
    uint64_t w36 = w2 ^ w33;
    uint64_t w37 = w8 ^ w28;
    uint64_t w38 = w26 ^ w37;
    uint64_t w39 = w35 ^ w38;
    uint64_t w40 = w29 ^ w35;
    uint64_t w41 = w0 ^ w31;
    uint64_t w42 = w20 ^ w28;
    uint64_t w43 = w32 ^ w36;
    uint64_t w44 = w40 ^ w41;
    uint64_t w45 = w3 ^ w19;
    uint64_t w46 = w44 ^ w45;
    uint64_t w47 = w27 ^ w42;
    uint64_t w48 = w43 ^ w47;
    uint64_t w49 = w30 ^ w41;
    uint64_t w50 = w43 ^ w49;
    uint64_t w51 = w50 & w48;
    uint64_t w52 = w46 & w39;
    uint64_t w53 = w39 ^ w48;
    uint64_t w54 = w50 ^ w51;
    uint64_t w55 = w46 ^ w50;
    uint64_t w56 = w48 ^ w51;
    uint64_t w57 = w50 ^ w52;
    uint64_t w58 = w48 ^ w52;
    uint64_t w59 = w53 & w57;
    uint64_t w60 = w39 & w54;
    uint64_t w61 = w55 & w58;
    uint64_t w62 = w46 & w56;
    uint64_t w63 = w48 ^ w59;
    uint64_t w64 = w50 ^ w61;
    uint64_t w65 = w63 ^ w64;
    uint64_t w66 = w46 ^ w62;
    uint64_t w67 = w57 ^ w66;
    uint64_t w68 = w64 ^ w67;
    uint64_t w69 = w52 ^ w60;
    uint64_t w70 = w53 ^ w69;
    uint64_t w71 = w67 ^ w70;
    uint64_t w72 = w65 ^ w71;
    uint64_t w73 = w63 ^ w70;
    uint64_t w74 = w67 & w24;
    uint64_t w75 = w67 & w6;
    uint64_t w76 = w64 & w18;
    uint64_t w77 = w64 & w9;
    uint64_t w78 = w68 & w7;
    uint64_t w79 = w68 & w11;
    uint64_t w80 = w70 & w21;
    uint64_t w81 = w70 & w22;
    uint64_t w82 = w63 & w10;
    uint64_t w83 = w63 & w17;
    uint64_t w84 = w73 & w16;
    uint64_t w85 = w73 & w13;
    uint64_t w86 = w71 & w25;
    uint64_t w87 = w71 & w23;
    uint64_t w88 = w65 & w20;
    uint64_t w89 = w65 & w19;
    uint64_t w90 = w72 & w15;
    uint64_t w91 = w72 & w14;
    uint64_t w92 = w82 ^ w84;
    uint64_t w93 = w75 ^ w77;
    uint64_t w94 = w87 ^ w93;
    uint64_t w95 = w84 ^ w94;
    uint64_t w96 = w86 ^ w88;
    uint64_t w97 = ~(w92 ^ w96);
    uint64_t w98 = w80 ^ w91;
    uint64_t w99 = w95 ^ w98;
    uint64_t w100 = w94 ^ w97;
    uint64_t w101 = w91 ^ w100;
    uint64_t w102 = w81 ^ w85;
    uint64_t w103 = w76 ^ w78;
    uint64_t w104 = w92 ^ w103;
    uint64_t w105 = w75 ^ w79;
    uint64_t w106 = w102 ^ w105;
    uint64_t w107 = w74 ^ w78;
    uint64_t w108 = w99 ^ w107;
    uint64_t w109 = w88 ^ w90;
    uint64_t w110 = ~(w99 ^ w109);
    uint64_t w111 = w89 ^ w102;
    uint64_t w112 = ~(w100 ^ w111);
    uint64_t w113 = w81 ^ w83;
    uint64_t w114 = w93 ^ w113;
    uint64_t w115 = w104 ^ w114;
    uint64_t w116 = w101 ^ w115;
    out[0] = w110;
    out[1] = w97;
    out[2] = w104;
    out[3] = w106;
    out[4] = w108;
    out[5] = w101;
    out[6] = w116;
    out[7] = w112;
}
static void bs_aes126(const uint64_t in[8], uint64_t out[8]) {
    uint64_t w0 = in[0];
    uint64_t w1 = in[1];
    uint64_t w2 = in[2];
    uint64_t w3 = in[3];
    uint64_t w4 = in[4];
    uint64_t w5 = in[5];
    uint64_t w6 = in[6];
    uint64_t w7 = in[7];
    uint64_t w8 = w4 ^ w5;
    uint64_t w9 = w0 ^ w2;
    uint64_t w10 = w1 ^ w2;
    uint64_t w11 = w8 ^ w9;
    uint64_t w12 = w5 ^ w10;
    uint64_t w13 = w6 ^ w12;
    uint64_t w14 = w6 ^ w11;
    uint64_t w15 = w3 ^ w14;
    uint64_t w16 = w8 ^ w15;
    uint64_t w17 = w7 ^ w16;
    uint64_t w18 = w10 ^ w17;
    uint64_t w19 = w13 ^ w18;
    uint64_t w20 = w14 ^ w18;
    uint64_t w21 = w11 ^ w19;
    uint64_t w22 = w0 ^ w12;
    uint64_t w23 = w15 ^ w22;
    uint64_t w24 = w17 ^ w22;
    uint64_t w25 = w17 ^ w23;
    uint64_t w26 = w8 ^ w23;
    uint64_t w27 = w18 & w24;
    uint64_t w28 = w20 & w25;
    uint64_t w29 = w14 & w15;
    uint64_t w30 = w13 & w7;
    uint64_t w31 = w12 & w17;
    uint64_t w32 = w6 & w16;
    uint64_t w33 = w19 & w26;
    uint64_t w34 = w21 & w23;
    uint64_t w35 = w11 & w8;
    uint64_t w36 = w0 ^ w18;
    uint64_t w37 = w31 ^ w36;
    uint64_t w38 = w3 ^ w37;
    uint64_t w39 = w28 ^ w37;
    uint64_t w40 = w29 ^ w32;
    uint64_t w41 = w39 ^ w40;
    uint64_t w42 = w33 ^ w38;
    uint64_t w43 = w32 ^ w34;
    uint64_t w44 = w42 ^ w43;
    uint64_t w45 = w41 ^ w44;
    uint64_t w46 = w0 ^ w35;
    uint64_t w47 = w2 ^ w30;
    uint64_t w48 = w43 ^ w46;
    uint64_t w49 = w47 ^ w48;
    uint64_t w50 = w44 ^ w49;
    uint64_t w51 = w5 ^ w27;
    uint64_t w52 = w40 ^ w51;
    uint64_t w53 = w47 ^ w52;
    uint64_t w54 = w48 ^ w52;
    uint64_t w55 = w41 ^ w53;
    uint64_t w56 = w45 ^ w54;
    uint64_t w57 = w54 & w49;
    uint64_t w58 = w45 & w44;
    uint64_t w59 = w56 & w50;
    uint64_t w60 = w49 & w24;
    uint64_t w61 = w49 & w18;
    uint64_t w62 = w44 & w25;
    uint64_t w63 = w44 & w20;
    uint64_t w64 = w50 & w15;
    uint64_t w65 = w50 & w14;
    uint64_t w66 = w54 & w7;
    uint64_t w67 = w54 & w13;
    uint64_t w68 = w45 & w17;
    uint64_t w69 = w45 & w12;
    uint64_t w70 = w56 & w16;
    uint64_t w71 = w56 & w6;
    uint64_t w72 = w53 & w26;
    uint64_t w73 = w53 & w19;
    uint64_t w74 = w41 & w23;
    uint64_t w75 = w41 & w21;
    uint64_t w76 = w55 & w8;
    uint64_t w77 = w55 & w11;
    uint64_t w78 = w73 ^ w75;
    uint64_t w79 = w72 ^ w74;
    uint64_t w80 = w74 ^ w76;
    uint64_t w81 = w62 ^ w79;
    uint64_t w82 = w64 ^ w81;
    uint64_t w83 = w60 ^ w80;
    uint64_t w84 = w64 ^ w83;
    uint64_t w85 = w81 ^ w83;
    uint64_t w86 = w68 ^ w79;
    uint64_t w87 = w70 ^ w86;
    uint64_t w88 = w75 ^ w77;
    uint64_t w89 = w66 ^ w80;
    uint64_t w90 = w70 ^ w89;
    uint64_t w91 = w86 ^ w89;
    uint64_t w92 = w63 ^ w78;
    uint64_t w93 = w65 ^ w92;
    uint64_t w94 = w61 ^ w88;
    uint64_t w95 = w65 ^ w94;
    uint64_t w96 = w92 ^ w94;
    uint64_t w97 = w55 ^ w58;
    uint64_t w98 = w59 ^ w97;
    uint64_t w99 = w53 ^ w57;
    uint64_t w100 = w59 ^ w99;
    uint64_t w101 = w97 ^ w99;
    uint64_t w102 = w67 ^ w88;
    uint64_t w103 = w71 ^ w102;
    uint64_t w104 = w69 ^ w78;
    uint64_t w105 = w71 ^ w104;
    uint64_t w106 = w102 ^ w104;
    uint64_t w107 = w98 & w103;
    uint64_t w108 = w100 & w105;
    uint64_t w109 = w101 & w106;
    uint64_t w110 = w98 & w95;
    uint64_t w111 = w100 & w93;
    uint64_t w112 = w101 & w96;
    uint64_t w113 = w98 & w90;
    uint64_t w114 = w100 & w87;
    uint64_t w115 = w101 & w91;
    uint64_t w116 = w98 & w84;
    uint64_t w117 = w100 & w82;
    uint64_t w118 = w101 & w85;
    uint64_t w119 = ~(w116 ^ w118);
    uint64_t w120 = w113 ^ w114;
    uint64_t w121 = w107 ^ w109;
    uint64_t w122 = w110 ^ w111;
    uint64_t w123 = w108 ^ w109;
    uint64_t w124 = w122 ^ w123;
    uint64_t w125 = w119 ^ w124;
    uint64_t w126 = w116 ^ w117;
    uint64_t w127 = w125 ^ w126;
    uint64_t w128 = w113 ^ w115;
    uint64_t w129 = w124 ^ w128;
    uint64_t w130 = w111 ^ w112;
    uint64_t w131 = ~(w125 ^ w130);
    uint64_t w132 = w120 ^ w122;
    uint64_t w133 = w119 ^ w132;
    out[0] = w127;
    out[1] = w119;
    out[2] = w120;
    out[3] = w121;
    out[4] = w129;
    out[5] = w125;
    out[6] = w133;
    out[7] = w131;
}
static void bs_dillon44(const uint64_t in[6], uint64_t out[6]) {
    uint64_t w0 = in[0];
    uint64_t w1 = in[1];
    uint64_t w2 = in[2];
    uint64_t w3 = in[3];
    uint64_t w4 = in[4];
    uint64_t w5 = in[5];
    uint64_t w6 = w0 ^ w1;
    uint64_t w7 = w2 ^ w6;
    uint64_t w8 = w0 & w1;
    uint64_t w9 = w0 & w7;
    uint64_t w10 = w1 & w7;
    uint64_t w11 = w5 ^ w8;
    uint64_t w12 = w1 ^ w11;
    uint64_t w13 = w9 ^ w12;
    uint64_t w14 = w2 ^ w4;
    uint64_t w15 = w10 ^ w14;
    uint64_t w16 = w3 ^ w11;
    uint64_t w17 = w7 ^ w16;
    uint64_t w18 = w15 & w13;
    uint64_t w19 = w15 & w17;
    uint64_t w20 = w13 & w17;
    uint64_t w21 = w3 ^ w9;
    uint64_t w22 = w19 ^ w21;
    uint64_t w23 = w2 ^ w22;
    uint64_t w24 = w7 ^ w22;
    uint64_t w25 = w1 ^ w22;
    uint64_t w26 = w15 ^ w21;
    uint64_t w27 = w20 ^ w26;
    uint64_t w28 = w0 ^ w27;
    uint64_t w29 = w16 ^ w18;
    uint64_t w30 = w22 ^ w29;
    uint64_t w31 = w0 ^ w30;
    uint64_t w32 = w1 ^ w27;
    uint64_t w33 = w32 & w25;
    uint64_t w34 = w24 & w31;
    uint64_t w35 = w28 & w30;
    uint64_t w36 = w7 & w30;
    uint64_t w37 = w27 & w23;
    uint64_t w38 = w30 ^ w32;
    uint64_t w39 = w32 ^ w33;
    uint64_t w40 = w34 ^ w39;
    uint64_t w41 = w7 ^ w40;
    uint64_t w42 = w36 ^ w38;
    uint64_t w43 = w37 ^ w42;
    uint64_t w44 = w29 ^ w43;
    uint64_t w45 = w2 ^ w29;
    uint64_t w46 = w40 ^ w45;
    uint64_t w47 = w8 ^ w35;
    uint64_t w48 = w34 ^ w47;
    uint64_t w49 = w43 ^ w48;
    out[0] = w44;
    out[1] = w41;
    out[2] = w30;
    out[3] = w46;
    out[4] = w38;
    out[5] = w49;
}
static void bs_fides45(const uint64_t in[6], uint64_t out[6]) {
    uint64_t w0 = in[0];
    uint64_t w1 = in[1];
    uint64_t w2 = in[2];
    uint64_t w3 = in[3];
    uint64_t w4 = in[4];
    uint64_t w5 = in[5];
    uint64_t w6 = ~(w0 ^ w2);
    uint64_t w7 = w6 ^ w1;
    uint64_t w8 = w4 ^ w5;
    uint64_t w9 = ~(w0 ^ w8);
    uint64_t w10 = w7 & w1;
    uint64_t w11 = w7 & w9;
    uint64_t w12 = w1 & w9;
    uint64_t w13 = w5 ^ w10;
    uint64_t w14 = w1 ^ w13;
    uint64_t w15 = w11 ^ w14;
    uint64_t w16 = w12 ^ w2;
    uint64_t w17 = w3 ^ w13;
    uint64_t w18 = w9 ^ w17;
    uint64_t w19 = w16 & w15;
    uint64_t w20 = w16 & w18;
    uint64_t w21 = w15 & w18;
    uint64_t w22 = w3 ^ w11;
    uint64_t w23 = w20 ^ w22;
    uint64_t w24 = w9 ^ w23;
    uint64_t w25 = w6 ^ w24;
    uint64_t w26 = w1 ^ w23;
    uint64_t w27 = w16 ^ w22;
    uint64_t w28 = w21 ^ w27;
    uint64_t w29 = w7 ^ w28;
    uint64_t w30 = w17 ^ w19;
    uint64_t w31 = w23 ^ w30;
    uint64_t w32 = w7 ^ w31;
    uint64_t w33 = w1 ^ w28;
    uint64_t w34 = w33 & w26;
    uint64_t w35 = w24 & w32;
    uint64_t w36 = w29 & w31;
    uint64_t w37 = w9 & w31;
    uint64_t w38 = w28 & w25;
    uint64_t w39 = w31 ^ w33;
    uint64_t w40 = w33 ^ w34;
    uint64_t w41 = w35 ^ w40;
    uint64_t w42 = w9 ^ w41;
    uint64_t w43 = w37 ^ w39;
    uint64_t w44 = w38 ^ w43;
    uint64_t w45 = w30 ^ w44;
    uint64_t w46 = w6 ^ w30;
    uint64_t w47 = w42 ^ w46;
    uint64_t w48 = w10 ^ w36;
    uint64_t w49 = w35 ^ w48;
    uint64_t w50 = w44 ^ w49;
    out[0] = w45;
    out[1] = w42;
    out[2] = w31;
    out[3] = w47;
    out[4] = w39;
    out[5] = w50;
}
static void bs_ea41(const uint64_t in[6], uint64_t out[6]) {
    uint64_t w0 = in[0];
    uint64_t w1 = in[1];
    uint64_t w2 = in[2];
    uint64_t w3 = in[3];
    uint64_t w4 = in[4];
    uint64_t w5 = in[5];
    uint64_t w6 = w0 & w1;
    uint64_t w7 = w0 & w2;
    uint64_t w8 = w1 & w2;
    uint64_t w9 = w2 ^ w5;
    uint64_t w10 = w6 ^ w9;
    uint64_t w11 = w1 ^ w4;
    uint64_t w12 = w7 ^ w11;
    uint64_t w13 = w6 ^ w12;
    uint64_t w14 = w0 ^ w3;
    uint64_t w15 = w1 ^ w2;
    uint64_t w16 = w8 ^ w15;
    uint64_t w17 = w14 ^ w16;
    uint64_t w18 = w17 & w13;
    uint64_t w19 = w17 & w10;
    uint64_t w20 = w13 & w10;
    uint64_t w21 = w5 ^ w12;
    uint64_t w22 = w19 ^ w21;
    uint64_t w23 = w15 ^ w22;
    uint64_t w24 = w0 ^ w22;
    uint64_t w25 = w17 ^ w21;
    uint64_t w26 = w20 ^ w25;
    uint64_t w27 = w1 ^ w26;
    uint64_t w28 = w10 ^ w18;
    uint64_t w29 = w23 ^ w28;
    uint64_t w30 = w0 ^ w29;
    uint64_t w31 = w26 ^ w29;
    uint64_t w32 = w0 ^ w27;
    uint64_t w33 = w26 & w22;
    uint64_t w34 = w23 & w30;
    uint64_t w35 = w32 & w29;
    uint64_t w36 = w2 & w31;
    uint64_t w37 = w27 & w24;
    uint64_t w38 = w24 ^ w33;
    uint64_t w39 = w35 ^ w38;
    uint64_t w40 = w32 ^ w34;
    uint64_t w41 = w38 ^ w40;
    uint64_t w42 = w2 ^ w6;
    uint64_t w43 = w39 ^ w42;
    uint64_t w44 = w16 ^ w37;
    uint64_t w45 = w30 ^ w44;
    uint64_t w46 = w36 ^ w45;
    out[0] = w46;
    out[1] = w41;
    out[2] = w43;
    out[3] = w26;
    out[4] = w24;
    out[5] = w29;
}
static const uint8_t REF_AES108[256] = { 0x63U, 0x7cU, 0x77U, 0x7bU, 0xf2U, 0x6bU, 0x6fU, 0xc5U, 0x30U, 0x01U, 0x67U, 0x2bU, 0xfeU, 0xd7U, 0xabU, 0x76U, 0xcaU, 0x82U, 0xc9U, 0x7dU, 0xfaU, 0x59U, 0x47U, 0xf0U, 0xadU, 0xd4U, 0xa2U, 0xafU, 0x9cU, 0xa4U, 0x72U, 0xc0U, 0xb7U, 0xfdU, 0x93U, 0x26U, 0x36U, 0x3fU, 0xf7U, 0xccU, 0x34U, 0xa5U, 0xe5U, 0xf1U, 0x71U, 0xd8U, 0x31U, 0x15U, 0x04U, 0xc7U, 0x23U, 0xc3U, 0x18U, 0x96U, 0x05U, 0x9aU, 0x07U, 0x12U, 0x80U, 0xe2U, 0xebU, 0x27U, 0xb2U, 0x75U, 0x09U, 0x83U, 0x2cU, 0x1aU, 0x1bU, 0x6eU, 0x5aU, 0xa0U, 0x52U, 0x3bU, 0xd6U, 0xb3U, 0x29U, 0xe3U, 0x2fU, 0x84U, 0x53U, 0xd1U, 0x00U, 0xedU, 0x20U, 0xfcU, 0xb1U, 0x5bU, 0x6aU, 0xcbU, 0xbeU, 0x39U, 0x4aU, 0x4cU, 0x58U, 0xcfU, 0xd0U, 0xefU, 0xaaU, 0xfbU, 0x43U, 0x4dU, 0x33U, 0x85U, 0x45U, 0xf9U, 0x02U, 0x7fU, 0x50U, 0x3cU, 0x9fU, 0xa8U, 0x51U, 0xa3U, 0x40U, 0x8fU, 0x92U, 0x9dU, 0x38U, 0xf5U, 0xbcU, 0xb6U, 0xdaU, 0x21U, 0x10U, 0xffU, 0xf3U, 0xd2U, 0xcdU, 0x0cU, 0x13U, 0xecU, 0x5fU, 0x97U, 0x44U, 0x17U, 0xc4U, 0xa7U, 0x7eU, 0x3dU, 0x64U, 0x5dU, 0x19U, 0x73U, 0x60U, 0x81U, 0x4fU, 0xdcU, 0x22U, 0x2aU, 0x90U, 0x88U, 0x46U, 0xeeU, 0xb8U, 0x14U, 0xdeU, 0x5eU, 0x0bU, 0xdbU, 0xe0U, 0x32U, 0x3aU, 0x0aU, 0x49U, 0x06U, 0x24U, 0x5cU, 0xc2U, 0xd3U, 0xacU, 0x62U, 0x91U, 0x95U, 0xe4U, 0x79U, 0xe7U, 0xc8U, 0x37U, 0x6dU, 0x8dU, 0xd5U, 0x4eU, 0xa9U, 0x6cU, 0x56U, 0xf4U, 0xeaU, 0x65U, 0x7aU, 0xaeU, 0x08U, 0xbaU, 0x78U, 0x25U, 0x2eU, 0x1cU, 0xa6U, 0xb4U, 0xc6U, 0xe8U, 0xddU, 0x74U, 0x1fU, 0x4bU, 0xbdU, 0x8bU, 0x8aU, 0x70U, 0x3eU, 0xb5U, 0x66U, 0x48U, 0x03U, 0xf6U, 0x0eU, 0x61U, 0x35U, 0x57U, 0xb9U, 0x86U, 0xc1U, 0x1dU, 0x9eU, 0xe1U, 0xf8U, 0x98U, 0x11U, 0x69U, 0xd9U, 0x8eU, 0x94U, 0x9bU, 0x1eU, 0x87U, 0xe9U, 0xceU, 0x55U, 0x28U, 0xdfU, 0x8cU, 0xa1U, 0x89U, 0x0dU, 0xbfU, 0xe6U, 0x42U, 0x68U, 0x41U, 0x99U, 0x2dU, 0x0fU, 0xb0U, 0x54U, 0xbbU, 0x16U };
static const uint8_t REF_AES109[256] = { 0x63U, 0x7cU, 0x77U, 0x7bU, 0xf2U, 0x6bU, 0x6fU, 0xc5U, 0x30U, 0x01U, 0x67U, 0x2bU, 0xfeU, 0xd7U, 0xabU, 0x76U, 0xcaU, 0x82U, 0xc9U, 0x7dU, 0xfaU, 0x59U, 0x47U, 0xf0U, 0xadU, 0xd4U, 0xa2U, 0xafU, 0x9cU, 0xa4U, 0x72U, 0xc0U, 0xb7U, 0xfdU, 0x93U, 0x26U, 0x36U, 0x3fU, 0xf7U, 0xccU, 0x34U, 0xa5U, 0xe5U, 0xf1U, 0x71U, 0xd8U, 0x31U, 0x15U, 0x04U, 0xc7U, 0x23U, 0xc3U, 0x18U, 0x96U, 0x05U, 0x9aU, 0x07U, 0x12U, 0x80U, 0xe2U, 0xebU, 0x27U, 0xb2U, 0x75U, 0x09U, 0x83U, 0x2cU, 0x1aU, 0x1bU, 0x6eU, 0x5aU, 0xa0U, 0x52U, 0x3bU, 0xd6U, 0xb3U, 0x29U, 0xe3U, 0x2fU, 0x84U, 0x53U, 0xd1U, 0x00U, 0xedU, 0x20U, 0xfcU, 0xb1U, 0x5bU, 0x6aU, 0xcbU, 0xbeU, 0x39U, 0x4aU, 0x4cU, 0x58U, 0xcfU, 0xd0U, 0xefU, 0xaaU, 0xfbU, 0x43U, 0x4dU, 0x33U, 0x85U, 0x45U, 0xf9U, 0x02U, 0x7fU, 0x50U, 0x3cU, 0x9fU, 0xa8U, 0x51U, 0xa3U, 0x40U, 0x8fU, 0x92U, 0x9dU, 0x38U, 0xf5U, 0xbcU, 0xb6U, 0xdaU, 0x21U, 0x10U, 0xffU, 0xf3U, 0xd2U, 0xcdU, 0x0cU, 0x13U, 0xecU, 0x5fU, 0x97U, 0x44U, 0x17U, 0xc4U, 0xa7U, 0x7eU, 0x3dU, 0x64U, 0x5dU, 0x19U, 0x73U, 0x60U, 0x81U, 0x4fU, 0xdcU, 0x22U, 0x2aU, 0x90U, 0x88U, 0x46U, 0xeeU, 0xb8U, 0x14U, 0xdeU, 0x5eU, 0x0bU, 0xdbU, 0xe0U, 0x32U, 0x3aU, 0x0aU, 0x49U, 0x06U, 0x24U, 0x5cU, 0xc2U, 0xd3U, 0xacU, 0x62U, 0x91U, 0x95U, 0xe4U, 0x79U, 0xe7U, 0xc8U, 0x37U, 0x6dU, 0x8dU, 0xd5U, 0x4eU, 0xa9U, 0x6cU, 0x56U, 0xf4U, 0xeaU, 0x65U, 0x7aU, 0xaeU, 0x08U, 0xbaU, 0x78U, 0x25U, 0x2eU, 0x1cU, 0xa6U, 0xb4U, 0xc6U, 0xe8U, 0xddU, 0x74U, 0x1fU, 0x4bU, 0xbdU, 0x8bU, 0x8aU, 0x70U, 0x3eU, 0xb5U, 0x66U, 0x48U, 0x03U, 0xf6U, 0x0eU, 0x61U, 0x35U, 0x57U, 0xb9U, 0x86U, 0xc1U, 0x1dU, 0x9eU, 0xe1U, 0xf8U, 0x98U, 0x11U, 0x69U, 0xd9U, 0x8eU, 0x94U, 0x9bU, 0x1eU, 0x87U, 0xe9U, 0xceU, 0x55U, 0x28U, 0xdfU, 0x8cU, 0xa1U, 0x89U, 0x0dU, 0xbfU, 0xe6U, 0x42U, 0x68U, 0x41U, 0x99U, 0x2dU, 0x0fU, 0xb0U, 0x54U, 0xbbU, 0x16U };
static const uint8_t REF_AES126[256] = { 0x63U, 0x7cU, 0x77U, 0x7bU, 0xf2U, 0x6bU, 0x6fU, 0xc5U, 0x30U, 0x01U, 0x67U, 0x2bU, 0xfeU, 0xd7U, 0xabU, 0x76U, 0xcaU, 0x82U, 0xc9U, 0x7dU, 0xfaU, 0x59U, 0x47U, 0xf0U, 0xadU, 0xd4U, 0xa2U, 0xafU, 0x9cU, 0xa4U, 0x72U, 0xc0U, 0xb7U, 0xfdU, 0x93U, 0x26U, 0x36U, 0x3fU, 0xf7U, 0xccU, 0x34U, 0xa5U, 0xe5U, 0xf1U, 0x71U, 0xd8U, 0x31U, 0x15U, 0x04U, 0xc7U, 0x23U, 0xc3U, 0x18U, 0x96U, 0x05U, 0x9aU, 0x07U, 0x12U, 0x80U, 0xe2U, 0xebU, 0x27U, 0xb2U, 0x75U, 0x09U, 0x83U, 0x2cU, 0x1aU, 0x1bU, 0x6eU, 0x5aU, 0xa0U, 0x52U, 0x3bU, 0xd6U, 0xb3U, 0x29U, 0xe3U, 0x2fU, 0x84U, 0x53U, 0xd1U, 0x00U, 0xedU, 0x20U, 0xfcU, 0xb1U, 0x5bU, 0x6aU, 0xcbU, 0xbeU, 0x39U, 0x4aU, 0x4cU, 0x58U, 0xcfU, 0xd0U, 0xefU, 0xaaU, 0xfbU, 0x43U, 0x4dU, 0x33U, 0x85U, 0x45U, 0xf9U, 0x02U, 0x7fU, 0x50U, 0x3cU, 0x9fU, 0xa8U, 0x51U, 0xa3U, 0x40U, 0x8fU, 0x92U, 0x9dU, 0x38U, 0xf5U, 0xbcU, 0xb6U, 0xdaU, 0x21U, 0x10U, 0xffU, 0xf3U, 0xd2U, 0xcdU, 0x0cU, 0x13U, 0xecU, 0x5fU, 0x97U, 0x44U, 0x17U, 0xc4U, 0xa7U, 0x7eU, 0x3dU, 0x64U, 0x5dU, 0x19U, 0x73U, 0x60U, 0x81U, 0x4fU, 0xdcU, 0x22U, 0x2aU, 0x90U, 0x88U, 0x46U, 0xeeU, 0xb8U, 0x14U, 0xdeU, 0x5eU, 0x0bU, 0xdbU, 0xe0U, 0x32U, 0x3aU, 0x0aU, 0x49U, 0x06U, 0x24U, 0x5cU, 0xc2U, 0xd3U, 0xacU, 0x62U, 0x91U, 0x95U, 0xe4U, 0x79U, 0xe7U, 0xc8U, 0x37U, 0x6dU, 0x8dU, 0xd5U, 0x4eU, 0xa9U, 0x6cU, 0x56U, 0xf4U, 0xeaU, 0x65U, 0x7aU, 0xaeU, 0x08U, 0xbaU, 0x78U, 0x25U, 0x2eU, 0x1cU, 0xa6U, 0xb4U, 0xc6U, 0xe8U, 0xddU, 0x74U, 0x1fU, 0x4bU, 0xbdU, 0x8bU, 0x8aU, 0x70U, 0x3eU, 0xb5U, 0x66U, 0x48U, 0x03U, 0xf6U, 0x0eU, 0x61U, 0x35U, 0x57U, 0xb9U, 0x86U, 0xc1U, 0x1dU, 0x9eU, 0xe1U, 0xf8U, 0x98U, 0x11U, 0x69U, 0xd9U, 0x8eU, 0x94U, 0x9bU, 0x1eU, 0x87U, 0xe9U, 0xceU, 0x55U, 0x28U, 0xdfU, 0x8cU, 0xa1U, 0x89U, 0x0dU, 0xbfU, 0xe6U, 0x42U, 0x68U, 0x41U, 0x99U, 0x2dU, 0x0fU, 0xb0U, 0x54U, 0xbbU, 0x16U };
static const uint8_t REF_DILLON44[64] = { 0x00U, 0x36U, 0x30U, 0x0dU, 0x0fU, 0x12U, 0x35U, 0x23U, 0x19U, 0x3fU, 0x2dU, 0x34U, 0x03U, 0x14U, 0x29U, 0x21U, 0x3bU, 0x24U, 0x02U, 0x22U, 0x0aU, 0x08U, 0x39U, 0x25U, 0x3cU, 0x13U, 0x2aU, 0x0eU, 0x32U, 0x1aU, 0x3aU, 0x18U, 0x27U, 0x1bU, 0x15U, 0x11U, 0x10U, 0x1dU, 0x01U, 0x3eU, 0x2fU, 0x28U, 0x33U, 0x38U, 0x07U, 0x2bU, 0x2cU, 0x26U, 0x1fU, 0x0bU, 0x04U, 0x1cU, 0x3dU, 0x2eU, 0x05U, 0x31U, 0x09U, 0x06U, 0x17U, 0x20U, 0x1eU, 0x0cU, 0x37U, 0x16U };
static const uint8_t REF_FIDES45[64] = { 0x36U, 0x00U, 0x30U, 0x0dU, 0x0fU, 0x12U, 0x23U, 0x35U, 0x3fU, 0x19U, 0x2dU, 0x34U, 0x03U, 0x14U, 0x21U, 0x29U, 0x08U, 0x0aU, 0x39U, 0x25U, 0x3bU, 0x24U, 0x22U, 0x02U, 0x1aU, 0x32U, 0x3aU, 0x18U, 0x3cU, 0x13U, 0x0eU, 0x2aU, 0x2eU, 0x3dU, 0x05U, 0x31U, 0x1fU, 0x0bU, 0x1cU, 0x04U, 0x0cU, 0x1eU, 0x37U, 0x16U, 0x09U, 0x06U, 0x20U, 0x17U, 0x1bU, 0x27U, 0x15U, 0x11U, 0x10U, 0x1dU, 0x3eU, 0x01U, 0x28U, 0x2fU, 0x33U, 0x38U, 0x07U, 0x2bU, 0x26U, 0x2cU };
static const uint8_t REF_EA41[64] = { 0x00U, 0x1eU, 0x31U, 0x2dU, 0x3bU, 0x22U, 0x0cU, 0x17U, 0x0aU, 0x15U, 0x19U, 0x11U, 0x05U, 0x3aU, 0x10U, 0x39U, 0x3cU, 0x01U, 0x2aU, 0x1aU, 0x28U, 0x12U, 0x1cU, 0x29U, 0x16U, 0x2eU, 0x24U, 0x04U, 0x33U, 0x2bU, 0x23U, 0x20U, 0x1bU, 0x30U, 0x14U, 0x32U, 0x13U, 0x34U, 0x2cU, 0x02U, 0x21U, 0x0dU, 0x09U, 0x3dU, 0x1fU, 0x18U, 0x07U, 0x1dU, 0x2fU, 0x26U, 0x03U, 0x08U, 0x0eU, 0x0bU, 0x36U, 0x37U, 0x35U, 0x3fU, 0x38U, 0x25U, 0x27U, 0x06U, 0x3eU, 0x0fU };

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

typedef void (*bs8_fn)(const uint64_t in[8], uint64_t out[8]);
typedef void (*bs6_fn)(const uint64_t in[6], uint64_t out[6]);

static int verify_bs8(bs8_fn fn, const uint8_t ref[256]) {
    for (int block = 0; block < 4; block++) {
        uint64_t in[8] = {0}, out[8] = {0};
        for (int lane = 0; lane < 64; lane++) {
            int x = block * 64 + lane;
            for (int b = 0; b < 8; b++) {
                if ((x >> b) & 1) in[b] |= (1ULL << lane);
            }
        }
        fn(in, out);
        for (int lane = 0; lane < 64; lane++) {
            int x = block * 64 + lane;
            uint8_t y = 0;
            for (int b = 0; b < 8; b++) {
                if ((out[b] >> lane) & 1ULL) y |= (uint8_t)(1U << b);
            }
            if (y != ref[x]) return 0;
        }
    }
    return 1;
}

static int verify_bs6(bs6_fn fn, const uint8_t ref[64]) {
    uint64_t in[6] = {0}, out[6] = {0};
    for (int lane = 0; lane < 64; lane++) {
        for (int b = 0; b < 6; b++) {
            if ((lane >> b) & 1) in[b] |= (1ULL << lane);
        }
    }
    fn(in, out);
    for (int lane = 0; lane < 64; lane++) {
        uint8_t y = 0;
        for (int b = 0; b < 6; b++) {
            if ((out[b] >> lane) & 1ULL) y |= (uint8_t)(1U << b);
        }
        if (y != ref[lane]) return 0;
    }
    return 1;
}

static volatile uint64_t g_sink = 0;

static void bench8(const char *label, int tot, int ands, int ad, int ld, bs8_fn fn, const uint8_t ref[256], uint64_t iters) {
    if (!verify_bs8(fn, ref)) {
        fprintf(stderr, "[FAIL] Verification failed for %s\n", label);
        exit(1);
    }
    uint64_t state[8] = {
        0x0123456789abcdefULL, 0xfedcba9876543210ULL,
        0x0f0f0f0f0f0f0f0fULL, 0x3333333333333333ULL,
        0x5555555555555555ULL, 0xa5a5a5a5a5a5a5a5ULL,
        0x1122334455667788ULL, 0x8877665544332211ULL
    };
    uint64_t out[8];
    /* Warmup */
    for (uint64_t i = 0; i < 100000ULL; i++) {
        fn(state, out);
        state[0] ^= out[0]; state[1] ^= out[1]; state[2] ^= out[2]; state[3] ^= out[3];
        state[4] ^= out[4]; state[5] ^= out[5]; state[6] ^= out[6]; state[7] ^= out[7];
    }
    double t0 = now_sec();
    for (uint64_t i = 0; i < iters; i++) {
        fn(state, out);
        state[0] = out[0]; state[1] = out[1]; state[2] = out[2]; state[3] = out[3];
        state[4] = out[4]; state[5] = out[5]; state[6] = out[6]; state[7] = out[7];
    }
    double dt = now_sec() - t0;
    g_sink ^= state[0] ^ state[7];
    double total_evals = (double)iters * 64.0;
    double ns_per_eval = (dt * 1e9) / total_evals;
    double m_sbox_per_s = (total_evals / dt) / 1e6;
    printf("%-24s %3d %3d %2d %2d   %7.3f ns/eval   %9.2f M-Sboxes/s\n",
           label, tot, ands, ad, ld, ns_per_eval, m_sbox_per_s);
}

static void bench6(const char *label, int tot, int ands, int ad, int ld, bs6_fn fn, const uint8_t ref[64], uint64_t iters) {
    if (!verify_bs6(fn, ref)) {
        fprintf(stderr, "[FAIL] Verification failed for %s\n", label);
        exit(1);
    }
    uint64_t state[6] = {
        0x0123456789abcdefULL, 0xfedcba9876543210ULL,
        0x0f0f0f0f0f0f0f0fULL, 0x3333333333333333ULL,
        0x5555555555555555ULL, 0xa5a5a5a5a5a5a5a5ULL
    };
    uint64_t out[6];
    for (uint64_t i = 0; i < 100000ULL; i++) {
        fn(state, out);
        state[0] ^= out[0]; state[1] ^= out[1]; state[2] ^= out[2];
        state[3] ^= out[3]; state[4] ^= out[4]; state[5] ^= out[5];
    }
    double t0 = now_sec();
    for (uint64_t i = 0; i < iters; i++) {
        fn(state, out);
        state[0] = out[0]; state[1] = out[1]; state[2] = out[2];
        state[3] = out[3]; state[4] = out[4]; state[5] = out[5];
    }
    double dt = now_sec() - t0;
    g_sink ^= state[0] ^ state[5];
    double total_evals = (double)iters * 64.0;
    double ns_per_eval = (dt * 1e9) / total_evals;
    double m_sbox_per_s = (total_evals / dt) / 1e6;
    printf("%-24s %3d %3d %2d %2d   %7.3f ns/eval   %9.2f M-Sboxes/s\n",
           label, tot, ands, ad, ld, ns_per_eval, m_sbox_per_s);
}

int main(void) {
    const uint64_t ITERS = 5000000ULL; /* 5M x 64 = 320M S-box evaluations per circuit */
    printf("=== 64-Way Bitsliced C99 S-Box Throughput Benchmark (320M evals/circuit) ===\n");
    printf("%-24s %3s %3s %2s %2s   %15s   %19s\n",
           "Circuit", "Tot", "AND", "AD", "LD", "Latency", "Throughput");
    printf("----------------------------------------------------------------------------\n");

    bench8("AES-108 (AD=5)", 108, 32, 5, 28, bs_aes108, REF_AES108, ITERS);
    bench8("AES-109 (AD=4)", 109, 33, 4, 26, bs_aes109, REF_AES109, ITERS);
    bench8("AES-126 (AD=3)", 126, 42, 3, 21, bs_aes126, REF_AES126, ITERS);
    bench6("Dillon-44 (AD=3)", 44, 11, 3, 11, bs_dillon44, REF_DILLON44, ITERS);
    bench6("FIDES-45 (AD=3)", 45, 11, 3, 14, bs_fides45, REF_FIDES45, ITERS);
    bench6("OpenButterfly-41 (AD=3)", 41, 11, 3, 11, bs_ea41, REF_EA41, ITERS);
    printf("----------------------------------------------------------------------------\n");
    printf("[PASS] All 6 bitsliced kernels verified on 2^n inputs and benchmarked (sink=0x%llx).\n",
           (unsigned long long)(g_sink & 0xffffULL));
    return 0;
}
