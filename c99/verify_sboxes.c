/*
 * Independent Zero-Float Verifier 2 (Strict C99) for the 2026 Cryptographic
 * S-Box World-Record Formal Verification Repository.
 *
 * Build: gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_sboxes c99/verify_sboxes.c
 * Run:   ./c99/verify_sboxes
 *
 * Independently parses all 16 circuit JSON files in data/, validates DAG structure,
 * gate counts, AND-depth, logic depth, exhaustive 2^n evaluation, exact match
 * against FIPS 197 AES / GB/T 32907 SM4 / exact Dillon (2010) / exact FIDES (CHES 2013),
 * bijectivity, involutivity, differential uniformity (DDT), nonlinearity (exact integer
 * FWHT), and algebraic degree (GF(2) Mobius transform).
 */

#include <ctype.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAX_GATES 256
#define MAX_WIRES 300
#define MAX_OUTS  16
#define MAX_FILE  65536

typedef enum {
    OP_AND  = 0,
    OP_XOR  = 1,
    OP_XNOR = 2,
    OP_NOT  = 3
} GateOp;

typedef struct {
    GateOp op;
    int a;
    int b;
} Gate;

typedef struct {
    int n_in;
    int n_out;
    int n_gates;
    Gate gates[MAX_GATES];
    int outputs[MAX_OUTS];
    int stat_and, stat_xor, stat_xnor, stat_not, stat_total, stat_ad, stat_ld;
} Circuit;

typedef enum {
    TGT_NONE       = 0,
    TGT_AES        = 1,
    TGT_SM4        = 2,
    TGT_DILLON2010 = 3,
    TGT_FIDES2013  = 4
} TargetKind;

typedef struct {
    const char *filename;
    int n;
    int total, c_and, c_xor, c_xnor, c_not, ad, ld;
    int delta, nl, deg;
    int involutory;
    TargetKind target;
} Spec;

static const uint8_t DILLON_2010[64] = {
     0, 54, 48, 13, 15, 18, 53, 35,
    25, 63, 45, 52,  3, 20, 41, 33,
    59, 36,  2, 34, 10,  8, 57, 37,
    60, 19, 42, 14, 50, 26, 58, 24,
    39, 27, 21, 17, 16, 29,  1, 62,
    47, 40, 51, 56,  7, 43, 44, 38,
    31, 11,  4, 28, 61, 46,  5, 49,
     9,  6, 23, 32, 30, 12, 55, 22
};

static const uint8_t FIDES_2013[64] = {
    54,  0, 48, 13, 15, 18, 35, 53,
    63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2,
    26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4,
    12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1,
    40, 47, 51, 56,  7, 43, 38, 44
};

static const Spec MANIFEST[16] = {
    {"aes_sbox_32and_ad5.json",            8, 108, 32, 73,  3, 0, 5, 28,  4, 112, 7, 0, TGT_AES},
    {"aes_sbox_33and_ad4.json",            8, 109, 33, 73,  3, 0, 4, 26,  4, 112, 7, 0, TGT_AES},
    {"aes_sbox_42and_ad3.json",            8, 126, 42, 82,  2, 0, 3, 21,  4, 112, 7, 0, TGT_AES},
    {"dillon_2010_6bit_11and_ad3.json",    6,  44, 11, 33,  0, 0, 3, 11,  2,  24, 4, 0, TGT_DILLON2010},
    {"fides_ches2013_6bit_11and_ad3.json", 6,  45, 11, 32,  2, 0, 3, 14,  2,  24, 4, 0, TGT_FIDES2013},
    {"dillon_ea_best_6bit_11and_ad3.json", 6,  41, 11, 30,  0, 0, 3, 11,  2,  24, 4, 0, TGT_NONE},
    {"dillon_2010_6bit_ad2.json",          6,  96, 32, 64,  0, 0, 2, 16,  2,  24, 4, 0, TGT_DILLON2010},
    {"dillon_ea_6bit_ad2.json",            6,  94, 32, 62,  0, 0, 2, 16,  2,  24, 4, 0, TGT_NONE},
    {"sm4_sbox_32and_ad5.json",            8, 113, 32, 68, 12, 1, 5, 23,  4, 112, 7, 0, TGT_SM4},
    {"sm4_sbox_33and_ad4.json",            8, 113, 33, 63, 15, 2, 4, 29,  4, 112, 7, 0, TGT_SM4},
    {"sm4_sbox_42and_ad3.json",            8, 130, 42, 79,  9, 0, 3, 19,  4, 112, 7, 0, TGT_SM4},
    {"s2_tower_inv_AD5_32AND.json",        8,  96, 32, 64,  0, 0, 5, 16,  4, 112, 7, 1, TGT_NONE},
    {"s2_tower_inv_AD4_33AND.json",        8,  98, 33, 65,  0, 0, 4, 14,  4, 112, 7, 1, TGT_NONE},
    {"s2_tower_inv_AD3_42AND.json",        8, 112, 42, 70,  0, 0, 3, 11,  4, 112, 7, 1, TGT_NONE},
    {"s2_md2_16and_chi53.json",            8,  63, 16, 47,  0, 0, 2, 12, 10,  96, 4, 0, TGT_NONE},
    {"s2_md3_18and_minv6_involutory.json", 8,  72, 18, 54,  0, 0, 3, 21, 10,  96, 6, 1, TGT_NONE}
};

static int popcnt8(unsigned int x) {
    int c = 0;
    while (x) {
        c += (int)(x & 1U);
        x >>= 1U;
    }
    return c;
}

static uint8_t gf256_mul(uint8_t a, uint8_t b, uint16_t poly) {
    uint8_t res = 0;
    for (int i = 0; i < 8; i++) {
        if (b & 1U) res ^= a;
        uint8_t hi = (uint8_t)(a & 0x80U);
        a = (uint8_t)(a << 1U);
        if (hi) a ^= (uint8_t)(poly & 0xFFU);
        b >>= 1U;
    }
    return res;
}

static uint8_t gf256_inv(uint8_t x, uint16_t poly) {
    if (x == 0) return 0;
    uint8_t res = 1;
    uint8_t base = x;
    int exp = 254;
    while (exp > 0) {
        if (exp & 1) res = gf256_mul(res, base, poly);
        base = gf256_mul(base, base, poly);
        exp >>= 1;
    }
    return res;
}

static uint8_t rotl8(uint8_t x, int r) {
    return (uint8_t)((x << r) | (x >> (8 - r)));
}

static void build_aes_table(uint8_t out[256]) {
    for (int x = 0; x < 256; x++) {
        uint8_t inv = gf256_inv((uint8_t)x, 0x11B);
        out[x] = (uint8_t)(inv ^ rotl8(inv, 1) ^ rotl8(inv, 2) ^ rotl8(inv, 3) ^ rotl8(inv, 4) ^ 0x63U);
    }
}

static uint8_t sm4_affine(uint8_t x) {
    return (uint8_t)(x ^ rotl8(x, 1) ^ rotl8(x, 3) ^ rotl8(x, 6) ^ rotl8(x, 7) ^ 0xD3U);
}

static void build_sm4_table(uint8_t out[256]) {
    for (int x = 0; x < 256; x++) {
        uint8_t u = sm4_affine((uint8_t)x);
        uint8_t v = gf256_inv(u, 0x1F5);
        out[x] = sm4_affine(v);
    }
}

static const char *skip_ws(const char *p) {
    while (*p && isspace((unsigned char)*p)) p++;
    return p;
}

static const char *find_key(const char *buf, const char *key) {
    char pat[64];
    snprintf(pat, sizeof(pat), "\"%s\"", key);
    const char *p = strstr(buf, pat);
    if (!p) return NULL;
    p += strlen(pat);
    p = skip_ws(p);
    if (*p != ':') return NULL;
    return skip_ws(p + 1);
}

static int parse_int(const char **pp, int *val) {
    const char *p = skip_ws(*pp);
    if (!isdigit((unsigned char)*p)) return 0;
    int v = 0;
    while (isdigit((unsigned char)*p)) {
        v = v * 10 + (*p - '0');
        p++;
    }
    *val = v;
    *pp = p;
    return 1;
}

static int parse_circuit_json(const char *path, Circuit *c) {
    FILE *f = fopen(path, "rb");
    if (!f) {
        fprintf(stderr, "Cannot open %s\n", path);
        return 0;
    }
    static char buf[MAX_FILE];
    size_t nread = fread(buf, 1, sizeof(buf) - 1, f);
    fclose(f);
    buf[nread] = '\0';

    memset(c, 0, sizeof(*c));
    const char *p;

    p = find_key(buf, "n_in");
    if (!p || !parse_int(&p, &c->n_in)) return 0;
    p = find_key(buf, "n_out");
    if (!p || !parse_int(&p, &c->n_out)) return 0;

    p = find_key(buf, "stats");
    if (!p) return 0;
    const char *sp;
    sp = find_key(p, "and");         if (!sp || !parse_int(&sp, &c->stat_and)) return 0;
    sp = find_key(p, "xor");         if (!sp || !parse_int(&sp, &c->stat_xor)) return 0;
    sp = find_key(p, "xnor");        if (!sp || !parse_int(&sp, &c->stat_xnor)) return 0;
    sp = find_key(p, "not");         if (!sp || !parse_int(&sp, &c->stat_not)) return 0;
    sp = find_key(p, "total");       if (!sp || !parse_int(&sp, &c->stat_total)) return 0;
    sp = find_key(p, "and_depth");   if (!sp || !parse_int(&sp, &c->stat_ad)) return 0;
    sp = find_key(p, "logic_depth"); if (!sp || !parse_int(&sp, &c->stat_ld)) return 0;

    p = find_key(buf, "outputs");
    if (!p || *p != '[') return 0;
    p++;
    int nout = 0;
    while (*p) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (nout >= MAX_OUTS) return 0;
        if (!parse_int(&p, &c->outputs[nout++])) return 0;
        p = skip_ws(p);
        if (*p == ',') p++;
    }
    if (nout != c->n_out) return 0;

    p = find_key(buf, "gates");
    if (!p || *p != '[') return 0;
    p++;
    while (*p) {
        p = skip_ws(p);
        if (*p == ']') break;
        if (*p != '[') return 0;
        p = skip_ws(p + 1);
        if (*p != '"') return 0;
        p++;
        char opbuf[16];
        int oi = 0;
        while (*p && *p != '"' && oi < 15) opbuf[oi++] = *p++;
        opbuf[oi] = '\0';
        if (*p != '"') return 0;
        p = skip_ws(p + 1);
        if (*p != ',') return 0;
        p++;

        if (c->n_gates >= MAX_GATES) return 0;
        Gate *g = &c->gates[c->n_gates++];
        if (strcmp(opbuf, "AND") == 0) g->op = OP_AND;
        else if (strcmp(opbuf, "XOR") == 0) g->op = OP_XOR;
        else if (strcmp(opbuf, "XNOR") == 0) g->op = OP_XNOR;
        else if (strcmp(opbuf, "NOT") == 0) g->op = OP_NOT;
        else return 0;

        if (!parse_int(&p, &g->a)) return 0;
        p = skip_ws(p);
        if (g->op == OP_NOT) {
            g->b = 0;
        } else {
            if (*p != ',') return 0;
            p++;
            if (!parse_int(&p, &g->b)) return 0;
            p = skip_ws(p);
        }
        if (*p != ']') return 0;
        p = skip_ws(p + 1);
        if (*p == ',') p++;
    }
    return 1;
}

static int verify_one(const Spec *sp, const uint8_t aes[256], const uint8_t sm4[256]) {
    char path[512];
    snprintf(path, sizeof(path), "data/%s", sp->filename);
    Circuit c;
    if (!parse_circuit_json(path, &c)) {
        fprintf(stderr, "[FAIL] JSON parse failed: %s\n", path);
        return 0;
    }
    if (c.n_in != sp->n || c.n_out != sp->n) {
        fprintf(stderr, "[FAIL] Dimension mismatch: %s\n", sp->filename);
        return 0;
    }

    int ad[MAX_WIRES], ld[MAX_WIRES];
    int c_and = 0, c_xor = 0, c_xnor = 0, c_not = 0;
    for (int i = 0; i < c.n_in; i++) {
        ad[i] = 0;
        ld[i] = 0;
    }
    for (int i = 0; i < c.n_gates; i++) {
        int w = c.n_in + i;
        Gate g = c.gates[i];
        if (g.a < 0 || g.a >= w) return 0;
        if (g.op != OP_NOT && (g.b < 0 || g.b >= w)) return 0;
        if (g.op == OP_AND) {
            c_and++;
            ad[w] = (ad[g.a] > ad[g.b] ? ad[g.a] : ad[g.b]) + 1;
            ld[w] = (ld[g.a] > ld[g.b] ? ld[g.a] : ld[g.b]) + 1;
        } else if (g.op == OP_XOR) {
            c_xor++;
            ad[w] = (ad[g.a] > ad[g.b] ? ad[g.a] : ad[g.b]);
            ld[w] = (ld[g.a] > ld[g.b] ? ld[g.a] : ld[g.b]) + 1;
        } else if (g.op == OP_XNOR) {
            c_xnor++;
            ad[w] = (ad[g.a] > ad[g.b] ? ad[g.a] : ad[g.b]);
            ld[w] = (ld[g.a] > ld[g.b] ? ld[g.a] : ld[g.b]) + 1;
        } else {
            c_not++;
            ad[w] = ad[g.a];
            ld[w] = ld[g.a] + 1;
        }
    }
    int max_ad = 0, max_ld = 0;
    int n_wires = c.n_in + c.n_gates;
    for (int i = 0; i < c.n_out; i++) {
        int o = c.outputs[i];
        if (o < 0 || o >= n_wires) return 0;
        if (ad[o] > max_ad) max_ad = ad[o];
        if (ld[o] > max_ld) max_ld = ld[o];
    }

    if (c.n_gates != sp->total || c_and != sp->c_and || c_xor != sp->c_xor ||
        c_xnor != sp->c_xnor || c_not != sp->c_not || max_ad != sp->ad || max_ld != sp->ld ||
        c.stat_total != sp->total || c.stat_and != sp->c_and || c.stat_xor != sp->c_xor ||
        c.stat_xnor != sp->c_xnor || c.stat_not != sp->c_not ||
        c.stat_ad != sp->ad || c.stat_ld != sp->ld) {
        fprintf(stderr, "[FAIL] Metric mismatch in %s\n", sp->filename);
        return 0;
    }

    int N = 1 << c.n_in;
    uint8_t tbl[256];
    uint8_t seen[256];
    memset(seen, 0, sizeof(seen));
    for (int x = 0; x < N; x++) {
        uint8_t v[MAX_WIRES];
        for (int b = 0; b < c.n_in; b++) v[b] = (uint8_t)((x >> b) & 1);
        for (int i = 0; i < c.n_gates; i++) {
            int w = c.n_in + i;
            Gate g = c.gates[i];
            if (g.op == OP_AND) v[w] = (uint8_t)(v[g.a] & v[g.b]);
            else if (g.op == OP_XOR) v[w] = (uint8_t)(v[g.a] ^ v[g.b]);
            else if (g.op == OP_XNOR) v[w] = (uint8_t)(1U ^ v[g.a] ^ v[g.b]);
            else v[w] = (uint8_t)(1U ^ v[g.a]);
        }
        uint8_t y = 0;
        for (int b = 0; b < c.n_out; b++) {
            if (v[c.outputs[b]]) y |= (uint8_t)(1U << b);
        }
        tbl[x] = y;
        seen[y] = 1;
    }

    for (int y = 0; y < N; y++) {
        if (!seen[y]) {
            fprintf(stderr, "[FAIL] Not bijective: %s\n", sp->filename);
            return 0;
        }
    }

    if (sp->target == TGT_AES && memcmp(tbl, aes, 256) != 0) {
        fprintf(stderr, "[FAIL] AES table mismatch: %s\n", sp->filename);
        return 0;
    }
    if (sp->target == TGT_SM4 && memcmp(tbl, sm4, 256) != 0) {
        fprintf(stderr, "[FAIL] SM4 table mismatch: %s\n", sp->filename);
        return 0;
    }
    if (sp->target == TGT_DILLON2010 && memcmp(tbl, DILLON_2010, 64) != 0) {
        fprintf(stderr, "[FAIL] Dillon (2010) table mismatch: %s\n", sp->filename);
        return 0;
    }
    if (sp->target == TGT_FIDES2013 && memcmp(tbl, FIDES_2013, 64) != 0) {
        fprintf(stderr, "[FAIL] FIDES (CHES 2013) table mismatch: %s\n", sp->filename);
        return 0;
    }

    int is_inv = 1;
    for (int x = 0; x < N; x++) {
        if (tbl[tbl[x]] != x) {
            is_inv = 0;
            break;
        }
    }
    if (is_inv != sp->involutory) {
        fprintf(stderr, "[FAIL] Involutivity mismatch: %s\n", sp->filename);
        return 0;
    }

    /* Exact DDT differential uniformity */
    int max_delta = 0;
    for (int dx = 1; dx < N; dx++) {
        int cnt[256];
        memset(cnt, 0, sizeof(cnt));
        for (int x = 0; x < N; x++) {
            int dy = tbl[x] ^ tbl[x ^ dx];
            cnt[dy]++;
            if (cnt[dy] > max_delta) max_delta = cnt[dy];
        }
    }
    if (max_delta != sp->delta) {
        fprintf(stderr, "[FAIL] DDT delta mismatch in %s: %d != %d\n", sp->filename, max_delta, sp->delta);
        return 0;
    }

    /* Exact integer FWHT nonlinearity */
    int max_abs_w = 0;
    for (int b = 1; b < N; b++) {
        int w[256];
        for (int x = 0; x < N; x++) {
            w[x] = (popcnt8((unsigned int)(b & tbl[x])) & 1) ? -1 : 1;
        }
        for (int step = 1; step < N; step <<= 1) {
            for (int i = 0; i < N; i += step * 2) {
                for (int j = i; j < i + step; j++) {
                    int u = w[j];
                    int v = w[j + step];
                    w[j] = u + v;
                    w[j + step] = u - v;
                }
            }
        }
        for (int a = 0; a < N; a++) {
            int av = w[a] < 0 ? -w[a] : w[a];
            if (av > max_abs_w) max_abs_w = av;
        }
    }
    int nl = (N - max_abs_w) / 2;
    if (nl != sp->nl) {
        fprintf(stderr, "[FAIL] NL mismatch in %s: %d != %d\n", sp->filename, nl, sp->nl);
        return 0;
    }

    /* Exact GF(2) Mobius algebraic degree */
    int max_deg = 0;
    for (int bit = 0; bit < c.n_out; bit++) {
        uint8_t f[256];
        for (int x = 0; x < N; x++) f[x] = (uint8_t)((tbl[x] >> bit) & 1U);
        for (int i = 0; i < c.n_in; i++) {
            int step = 1 << i;
            for (int j = 0; j < N; j += step * 2) {
                for (int k = j; k < j + step; k++) {
                    f[k + step] ^= f[k];
                }
            }
        }
        for (int m = 0; m < N; m++) {
            if (f[m]) {
                int d = popcnt8((unsigned int)m);
                if (d > max_deg) max_deg = d;
            }
        }
    }
    if (max_deg != sp->deg) {
        fprintf(stderr, "[FAIL] Degree mismatch in %s: %d != %d\n", sp->filename, max_deg, sp->deg);
        return 0;
    }

    printf("%-36s %2d %4d %3d %3d %3d %3d %2d %2d %3d %3d %3d %3s\n",
           sp->filename, sp->n, sp->total, sp->c_and, sp->c_xor, sp->c_xnor,
           sp->c_not, sp->ad, sp->ld, max_delta, nl, max_deg, is_inv ? "YES" : "no");
    return 1;
}

int main(void) {
    uint8_t aes[256], sm4[256];
    build_aes_table(aes);
    build_sm4_table(sm4);
    if (sm4[0x00] != 0xD6 || sm4[0x01] != 0x90 || sm4[0xFF] != 0x48 || aes[0x00] != 0x63 || aes[0xFF] != 0x16) {
        fprintf(stderr, "[FAIL] Internal reference table sanity check failed!\n");
        return 1;
    }

    printf("=== Verifier 2 (Strict C99, zero-float) ===\n");
    printf("%-36s %2s %4s %3s %3s %3s %3s %2s %2s %3s %3s %3s %3s\n",
           "Circuit", "n", "Tot", "AND", "XOR", "XNR", "NOT", "AD", "LD", "dlt", "NL", "deg", "Inv");
    printf("-------------------------------------------------------------------------------\n");

    for (int i = 0; i < 16; i++) {
        if (!verify_one(&MANIFEST[i], aes, sm4)) return 1;
    }
    printf("[PASS] All 16 circuits independently verified in strict C99 (zero floats).\n");
    return 0;
}
