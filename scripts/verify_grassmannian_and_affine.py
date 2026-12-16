#!/usr/bin/env python3
"""
Deterministic Reproducible Verification of:
  1. The Grassmannian Gr(2, 6) / Y rank-2 alternating-form spectrum across all
     5 APN Open Butterfly parameter pairs (a, b) in {(2,1),(4,1),(4,2),(6,1),(6,4)},
     reproducing all 497 projected forms, the exact coset-intersection histogram
     {0: 189, 1: 224, 2: 84} (zero forms with >= 3 hits => 4-AND Layer 3 impossible
     in the Open Butterfly modulo-Y decomposition), and an explicit 5-AND Layer-3
     decomposition from an h(r) = 2 pivot.
  2. The exact affine equivalence between Dillon's 2010 6-bit APN permutation
     (Browning et al., Contemp. Math. 2010) and the FIDES 6-bit APN S-box
     (Bilgin et al., CHES 2013):
         S_Dillon2010(x) = S_FIDES2013(1 XOR M * x),
     where M has LSB-first columns (1, 3, 5, 8, 21, 48) and M^{-1} has columns
     (1, 3, 5, 8, 20, 52), together with functional verification of both 11-AND
     circuits in data/.

Pure Python 3 standard library — zero external dependencies, zero floating point.
"""

from __future__ import annotations

import json
import os
import sys
from collections import Counter
from typing import Dict, List, Tuple

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(REPO_ROOT, "data")

# Exact Dillon (2010) 6-bit APN permutation (Browning, Dillon, McQuistan, Wolfe 2010)
DILLON_2010_TABLE: List[int] = [
     0, 54, 48, 13, 15, 18, 53, 35,
    25, 63, 45, 52,  3, 20, 41, 33,
    59, 36,  2, 34, 10,  8, 57, 37,
    60, 19, 42, 14, 50, 26, 58, 24,
    39, 27, 21, 17, 16, 29,  1, 62,
    47, 40, 51, 56,  7, 43, 44, 38,
    31, 11,  4, 28, 61, 46,  5, 49,
     9,  6, 23, 32, 30, 12, 55, 22,
]

# Exact FIDES (Bilgin et al., CHES 2013) 6-bit APN S-box
FIDES_2013_TABLE: List[int] = [
    54,  0, 48, 13, 15, 18, 35, 53,
    63, 25, 45, 52,  3, 20, 33, 41,
     8, 10, 57, 37, 59, 36, 34,  2,
    26, 50, 58, 24, 60, 19, 14, 42,
    46, 61,  5, 49, 31, 11, 28,  4,
    12, 30, 55, 22,  9,  6, 32, 23,
    27, 39, 21, 17, 16, 29, 62,  1,
    40, 47, 51, 56,  7, 43, 38, 44,
]

# Affine equivalence A(x) = 1 XOR M*x, A^{-1}(y) = M^{-1}*(y XOR 1)
FIDES_M_COLS: Tuple[int, ...] = (1, 3, 5, 8, 21, 48)
FIDES_MINV_COLS: Tuple[int, ...] = (1, 3, 5, 8, 20, 52)


def gf8_mul(a: int, b: int) -> int:
    """Exact multiplication in GF(2^3) = GF(2)[t]/(t^3 + t + 1)."""
    r = 0
    for _ in range(3):
        if b & 1:
            r ^= a
        hi = a & 4
        a = (a << 1) & 7
        if hi:
            a ^= 3
        b >>= 1
    return r


def gf8_cube(x: int) -> int:
    return gf8_mul(gf8_mul(x, x), x)


def apply_mat6(cols: Tuple[int, ...], x: int) -> int:
    y = 0
    for i in range(6):
        if (x >> i) & 1:
            y ^= cols[i]
    return y


def fides_affine_A(x: int) -> int:
    return 1 ^ apply_mat6(FIDES_M_COLS, x)


def fides_affine_A_inv(y: int) -> int:
    return apply_mat6(FIDES_MINV_COLS, y ^ 1)


def verify_grassmannian() -> None:
    print("=== Part 1: Grassmannian Gr(2, 6) / Y Open Butterfly Layer-3 Analysis ===")
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6) if j >= 3]
    assert len(pairs) == 12
    pair_idx = {p: k for k, p in enumerate(pairs)}

    # Build all 651 rank-2 alternating forms in Gr(2, 6) and project mod Y
    R_witness: Dict[int, Tuple[int, int]] = {}
    gr26_count = 0
    seen_full = set()
    all_pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    for u in range(1, 64):
        for w in range(u + 1, 64):
            full_vec = 0
            for idx, (i, j) in enumerate(all_pairs):
                bit = (((u >> i) & 1) & ((w >> j) & 1)) ^ (((u >> j) & 1) & ((w >> i) & 1))
                if bit:
                    full_vec |= 1 << idx
            if full_vec not in seen_full:
                seen_full.add(full_vec)
                gr26_count += 1
            proj = 0
            for (i, j), k in pair_idx.items():
                bit = (((u >> i) & 1) & ((w >> j) & 1)) ^ (((u >> j) & 1) & ((w >> i) & 1))
                if bit:
                    proj |= 1 << k
            if proj != 0 and proj not in R_witness:
                R_witness[proj] = (u, w)

    assert gr26_count == 651, f"Expected |Gr(2,6)| = 651, got {gr26_count}"
    assert len(R_witness) == 497, f"Expected |R| = 497, got {len(R_witness)}"
    R = set(R_witness.keys())
    print(f"[PASS] |Gr(2, 6)| = {gr26_count} rank-2 forms; |R| = |Gr(2, 6)/Y \\ {{0}}| = {len(R)}.")

    apn_params = [(2, 1), (4, 1), (4, 2), (6, 1), (6, 4)]
    for a, b in apn_params:
        basis = []
        for bit in range(3):
            vec = 0

            def eval_v(z: int) -> int:
                y = z & 7
                u = (z >> 3) & 7
                val = gf8_cube(y ^ gf8_mul(a, u)) ^ gf8_mul(b, gf8_cube(u))
                return (val >> bit) & 1

            f0 = eval_v(0)
            for (i, j), k in pair_idx.items():
                bij = eval_v((1 << i) ^ (1 << j)) ^ eval_v(1 << i) ^ eval_v(1 << j) ^ f0
                if bij:
                    vec |= 1 << k
            basis.append(vec)

        V_nz = []
        for mask in range(1, 8):
            v = 0
            for k in range(3):
                if (mask >> k) & 1:
                    v ^= basis[k]
            V_nz.append(v)

        assert len(set(V_nz)) == 7 and 0 not in V_nz, f"dim(V_{a,b}) != 3"
        assert all(v not in R for v in V_nz), f"V_{a,b}* intersects R!"

        hist = Counter()
        pivots_h2 = []
        for r in R:
            hits = [v for v in V_nz if (r ^ v) in R]
            hist[len(hits)] += 1
            if len(hits) == 2:
                pivots_h2.append((r, hits[0], hits[1]))

        expected_hist = {0: 189, 1: 224, 2: 84}
        assert dict(hist) == expected_hist, f"Histogram mismatch for ({a},{b}): {dict(hist)}"
        assert max(hist.keys()) == 2, f"Found >= 3 hits for ({a},{b})!"

        # Construct an explicit 5-AND spanning set from the first h(r)=2 pivot:
        # r1 = r, r2 = r ^ v1, r3 = r ^ v2 span v1 and v2 in 3 ANDs; any third independent
        # vector v3 in V_nz \ {v1, v2, v1^v2} is written as r4 ^ r5 (using any h>=1 pivot).
        r1, v1, v2 = pivots_h2[0]
        r2, r3 = r1 ^ v1, r1 ^ v2
        v3 = next(v for v in V_nz if v not in (v1, v2, v1 ^ v2))
        r4 = next(r for r in R if (r ^ v3) in R)
        r5 = r4 ^ v3
        assert {r1, r2, r3, r4, r5}.issubset(R)
        span_set = set()
        for mask in range(32):
            acc = 0
            for idx, r in enumerate((r1, r2, r3, r4, r5)):
                if (mask >> idx) & 1:
                    acc ^= r
            span_set.add(acc)
        assert all(v in span_set for v in V_nz), f"5-AND set failed to span V_{a,b}"
        print(f"  (a,b)=({a},{b}): hist={dict(sorted(hist.items()))}, max_hits=2, explicit 5-AND span verified.")

    print("[PASS] All 5 APN Open Butterfly parameters satisfy max coset hits = 2 (5-AND Layer 3 is tight mod Y).")


def eval_json_circuit(path: str) -> Tuple[List[int], Dict[str, int]]:
    with open(path, "r", encoding="utf-8") as f:
        obj = json.load(f)
    n_in = obj["n_in"]
    gates = obj["gates"]
    outputs = obj["outputs"]
    tbl = []
    for x in range(1 << n_in):
        v = [(x >> i) & 1 for i in range(n_in)] + [0] * len(gates)
        for i, g in enumerate(gates):
            w = n_in + i
            op = g[0]
            if op == "AND":
                v[w] = v[g[1]] & v[g[2]]
            elif op == "XOR":
                v[w] = v[g[1]] ^ v[g[2]]
            elif op == "XNOR":
                v[w] = 1 ^ v[g[1]] ^ v[g[2]]
            elif op == "NOT":
                v[w] = 1 ^ v[g[1]]
            else:
                raise ValueError(f"Unknown gate {op}")
        y = 0
        for b, o in enumerate(outputs):
            if v[o]:
                y |= 1 << b
        tbl.append(y)
    return tbl, obj["stats"]


def verify_dillon_fides_affine() -> None:
    print("\n=== Part 2: Exact Dillon (2010) <-> FIDES (CHES 2013) Affine Equivalence ===")
    for x in range(64):
        y = fides_affine_A(x)
        assert fides_affine_A_inv(y) == x, f"A_inv(A({x})) != {x}"
        assert DILLON_2010_TABLE[x] == FIDES_2013_TABLE[y], (
            f"Affine relation failed at x={x}: Dillon={DILLON_2010_TABLE[x]} != FIDES(A(x))={FIDES_2013_TABLE[y]}"
        )
    for y in range(64):
        assert fides_affine_A(fides_affine_A_inv(y)) == y
        assert FIDES_2013_TABLE[y] == DILLON_2010_TABLE[fides_affine_A_inv(y)]
    print("[PASS] Verified S_Dillon2010(x) = S_FIDES2013(1 XOR M*x) for all 64 inputs.")
    print(f"       M columns      = {FIDES_M_COLS}")
    print(f"       M^(-1) columns = {FIDES_MINV_COLS}")

    dillon_path = os.path.join(DATA_DIR, "dillon_2010_6bit_11and_ad3.json")
    fides_path = os.path.join(DATA_DIR, "fides_ches2013_6bit_11and_ad3.json")
    if os.path.isfile(dillon_path):
        tbl_d, st_d = eval_json_circuit(dillon_path)
        assert tbl_d == DILLON_2010_TABLE, "dillon_2010_6bit_11and_ad3.json mismatch!"
        assert st_d["and"] == 11 and st_d["and_depth"] == 3 and st_d["not"] == 0
        print(f"[PASS] {os.path.basename(dillon_path)} == exact Dillon (2010): {st_d}")
    if os.path.isfile(fides_path):
        tbl_f, st_f = eval_json_circuit(fides_path)
        assert tbl_f == FIDES_2013_TABLE, "fides_ches2013_6bit_11and_ad3.json mismatch!"
        assert st_f["and"] == 11 and st_f["and_depth"] == 3 and st_f["not"] == 0
        print(f"[PASS] {os.path.basename(fides_path)} == exact FIDES (CHES 2013): {st_f}")


def main() -> int:
    verify_grassmannian()
    verify_dillon_fides_affine()
    print("\n[ALL PASS] Grassmannian Gr(2,6)/Y spectrum and Dillon/FIDES affine equivalence verified.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
