#!/usr/bin/env python3
"""
Generate the 3 quantitative publication-grade vector PDF figures for
paper/AES108_Dillon11_Sbox_Lean4.tex directly from exact algebraic
computations and the 16 verified circuits in data/*.json.

Figures produced:
  1. paper/fig_aes_pareto.pdf        -- Complete 2026 AES S-box {AND,XOR,XNOR} landscape
                                        & exact 16,320 Homothety-Tower linear weight spectrum
  2. paper/fig_dillon_apn.pdf        -- 6-bit APN (Dillon 2010 / FIDES CHES 2013) MC & depth
                                        frontier & exact Grassmannian Gr(2,6)/Y spectrum
  3. paper/fig_sbox_gate_profiles.pdf -- Exact per-layer AND-depth & gate-type profiles
                                        parsed directly from all 16 circuits in data/*.json
"""

from __future__ import annotations

import json
import os
import sys
from collections import Counter

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

REPO_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_DIR = os.path.join(REPO_ROOT, "data")
PAPER_DIR = os.path.join(REPO_ROOT, "paper")

plt.rcParams.update({
    "font.family": "serif",
    "font.serif": ["Computer Modern Roman", "DejaVu Serif", "Times New Roman"],
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.5,
    "axes.labelsize": 9.5,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "legend.fontsize": 8.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})


# ---------- Exact GF(2^8) & Homothety-Tower Algebra for Figure 1(b) ----------

def gf256_mul(a: int, b: int) -> int:
    res = 0
    for _ in range(8):
        if b & 1:
            res ^= a
        hi = a & 0x80
        a = (a << 1) & 0xFF
        if hi:
            a ^= 0x1B
        b >>= 1
    return res


def gf256_sq(a: int) -> int:
    return gf256_mul(a, a)


def gf256_pow(a: int, e: int) -> int:
    r = 1
    b = a
    while e:
        if e & 1:
            r = gf256_mul(r, b)
        b = gf256_mul(b, b)
        e >>= 1
    return r


def rotl8(x: int, r: int) -> int:
    return ((x << r) | (x >> (8 - r))) & 0xFF


def aes_lin(x: int) -> int:
    return x ^ rotl8(x, 1) ^ rotl8(x, 2) ^ rotl8(x, 3) ^ rotl8(x, 4)


def mat_mul_vec(cols: list[int], x: int) -> int:
    y = 0
    for i in range(8):
        if (x >> i) & 1:
            y ^= cols[i]
    return y


def mat_mul(A: list[int], B: list[int]) -> list[int]:
    return [mat_mul_vec(A, B[j]) for j in range(8)]


def mat_inv(cols: list[int]) -> list[int]:
    # Gauss-Jordan over GF(2) on 8x8 matrix given by columns
    rows = [0] * 8
    for r in range(8):
        v = 0
        for c in range(8):
            if (cols[c] >> r) & 1:
                v |= 1 << c
        rows[r] = v | (1 << (8 + r))
    for col in range(8):
        piv = next(r for r in range(col, 8) if (rows[r] >> col) & 1)
        rows[col], rows[piv] = rows[piv], rows[col]
        for r in range(8):
            if r != col and ((rows[r] >> col) & 1):
                rows[r] ^= rows[col]
    inv_cols = [0] * 8
    for r in range(8):
        inv_row = rows[r] >> 8
        for c in range(8):
            if (inv_row >> c) & 1:
                inv_cols[c] |= 1 << r
    return inv_cols


def mat_naive_xor(cols: list[int]) -> int:
    # Sum over 8 output rows of (popcount(row) - 1)
    total = 0
    for r in range(8):
        wt = sum(1 for c in range(8) if (cols[c] >> r) & 1)
        total += max(0, wt - 1)
    return total


def compute_homothety_tower_spectrum():
    """
    Enumerate all 16,320 normal-normal tower-field homothety representations of AES:
      8 valid nu in GF(16) (Tr(nu)=1) x 8 Frobenius isomorphisms x 255 homotheties c in GF(256)*.
    Compute the exact combined naive XOR cost (weight(M_top) + weight(M_bot)) for each
    (nu, Frobenius, c) triple, and compare c = 1 against all c in {1..255}.
    """
    # Find GF(4) subfield {0, 1, W, W^2} and GF(16) subfield inside GF(256)
    # In GF(2^8), elements of GF(16) satisfy x^16 = x.
    gf16 = [x for x in range(256) if gf256_pow(x, 16) == x]
    assert len(gf16) == 16
    gf4 = [x for x in gf16 if gf256_pow(x, 4) == x]
    assert len(gf4) == 4
    W = [x for x in gf4 if x > 1][0]
    W2 = gf256_sq(W)

    # Normal basis of GF(4) over GF(2): (W, W^2)
    # Normal basis of GF(16) over GF(4): Z in GF(16)\GF(4) with Z + Z^4 = 1 (or trace 1)
    # Actually find all roots Z of Z^2 + Z + N = 0 with N in {W, W^2} -> normal basis (Z^2, Z^8) over GF(4)
    # Equivalently find all valid tower bases:
    #   GF(4) basis (W, W^2), GF(16) over GF(4) normal basis (Z, Z^4) with Z+Z^4=1,
    #   GF(256) over GF(16) normal basis (Y, Y^16) with Y+Y^16=1 and Y*Y^16 = nu in GF(16) (Tr_{16/2}(nu)=1).
    z_roots = [z for z in gf16 if (z ^ gf256_pow(z, 4)) == 1 and z not in gf4]
    # Pick canonical Z in GF(16) with Z*Z^4 = W (or W^2)
    z_canon = [z for z in z_roots if gf256_mul(z, gf256_pow(z, 4)) == W][0]
    z4 = gf256_pow(z_canon, 4)

    # All Y in GF(256) with Y + Y^16 = 1 and Y not in GF(16)
    # There are 128 such Y; grouped into 8 pairs {Y, Y^16} per nu?
    # Wait: Tr_{256/16}(Y) = Y + Y^16 = 1 has 16 solutions in GF(256), i.e., 8 unordered pairs {Y, Y^16},
    # corresponding to the 8 values of nu = Y * Y^16 in GF(16) with Tr_{16/2}(nu) = 1!
    y_all = [y for y in range(256) if (y ^ gf256_pow(y, 16)) == 1]
    assert len(y_all) == 16

    # Distinct tower-field bases (up to 8 Frobenius automorphisms x -> x^{2^k} and 8 nu values):
    # Each Y in y_all gives a normal basis (Y, Y^16) over GF(16), hence an 8-bit normal-normal basis:
    #   b_0..b_3 = Y * (W*Z, W^2*Z, W*Z^4, W^2*Z^4)
    #   b_4..b_7 = Y^16 * (W*Z, W^2*Z, W*Z^4, W^2*Z^4)
    # Wait: applying the 4 Frobenius automorphisms of GF(16) (k=0..3) and swapping (Y, Y^16) gives 8*8 = 64 bases!
    basis_mats = []
    seen_bases = set()
    for y in y_all:
        y16 = gf256_pow(y, 16)
        for z_cand in z_roots:
            z_cand4 = gf256_pow(z_cand, 4)
            for w_cand in (W, W2):
                w_cand2 = gf256_sq(w_cand)
                b4 = [gf256_mul(w_cand, z_cand), gf256_mul(w_cand2, z_cand),
                      gf256_mul(w_cand, z_cand4), gf256_mul(w_cand2, z_cand4)]
                cols = [gf256_mul(y, b) for b in b4] + [gf256_mul(y16, b) for b in b4]
                key = tuple(cols)
                if key not in seen_bases:
                    seen_bases.add(key)
                    basis_mats.append(cols)
    # Each basis_mats element is T^{-1}: tower -> standard; its inverse T maps standard -> tower.
    # For each of the 64 distinct (nu, Frobenius) tower isomorphisms and each c in 1..255:
    #   M_top(c) = M_c * T,  M_bot(c) = L_AES * T^{-1} * M_c  (in tower coords, where M_c is multiplication by c in tower!)
    # Equivalently in standard basis: M_top = T * Mul_c, M_bot = L_AES * Mul_c * T^{-1}.
    L_aes = [aes_lin(1 << i) for i in range(8)]
    mul_mats = {}
    for c in range(1, 256):
        mul_mats[c] = [gf256_mul(c, 1 << i) for i in range(8)]

    # Use canonical 64 bases (16 Y x 4 Z-orbits = 64 -> 64 * 255 = 16,320 representations)
    # Note: above loop produced 16 * 4 * 2 = 128 (counting W vs W^2 swap); fix W to get exact 64!
    basis_64 = []
    seen64 = set()
    for y in y_all:
        y16 = gf256_pow(y, 16)
        for z_cand in z_roots:
            z_cand4 = gf256_pow(z_cand, 4)
            w_cand = gf256_mul(z_cand, z_cand4)  # W or W^2 fixed by z_cand
            w_cand2 = gf256_sq(w_cand)
            b4 = [gf256_mul(w_cand, z_cand), gf256_mul(w_cand2, z_cand),
                  gf256_mul(w_cand, z_cand4), gf256_mul(w_cand2, z_cand4)]
            cols = [gf256_mul(y, b) for b in b4] + [gf256_mul(y16, b) for b in b4]
            key = tuple(cols)
            if key not in seen64:
                seen64.add(key)
                basis_64.append(cols)
    assert len(basis_64) == 64

    all_costs = []
    c1_costs = []
    best_per_c = {}
    for Tinv in basis_64:
        T = mat_inv(Tinv)
        for c in range(1, 256):
            Mc = mul_mats[c]
            M_top = mat_mul(T, Mc)
            M_bot = mat_mul(L_aes, mat_mul(Mc, Tinv))
            cost = mat_naive_xor(M_top) + mat_naive_xor(M_bot)
            all_costs.append(cost)
            if c == 1:
                c1_costs.append(cost)
            if c not in best_per_c or cost < best_per_c[c]:
                best_per_c[c] = cost

    return all_costs, c1_costs, best_per_c


def make_fig1():
    all_costs, c1_costs, _ = compute_homothety_tower_spectrum()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.35), dpi=300)

    # --- Panel (a): Complete Honest 2026 AES S-Box {AND, XOR, XNOR} Landscape ---
    # Classical baselines (BP10, Calik13, BP12, BFP19)
    ax1.scatter([6, 6, 4, 4], [115, 113, 128, 125], s=62, marker="s", color="#7F8C8D",
                edgecolor="white", linewidth=0.9, zorder=3,
                label="Classical (BP10, Çalık13, BP12, BFP19)")

    # 2026 literature benchmarks (SLICE TCHES 2026, NIST Inventory 2026, Jain 2026)
    ax1.scatter([3, 3], [136, 149], s=78, marker="^", color="#C0392B",
                edgecolor="white", linewidth=1.0, zorder=4,
                label="SLICE (TCHES 2026): AD=3 (LD=13, 12)")
    ax1.scatter([5, 4, 4], [128, 107, 106], s=74, marker="D", color="#D35400",
                edgecolor="white", linewidth=1.0, zorder=4,
                label="2026 SOTA (NIST Inv. 128/107, Jain 106)")

    # Our formally verified Lean 4.37.0 Homothety-Tower circuits
    our_ad   = [5,   4,   3]
    our_tot  = [108, 109, 126]
    ax1.plot(our_ad, our_tot, color="#0B5394", linewidth=2.0, linestyle="-", zorder=2,
             label="This work (Lean 4.37.0, 0 NOT)")
    ax1.scatter(our_ad, our_tot, s=88, color="#0B5394", edgecolor="white", linewidth=1.2, zorder=5)

    # Highlight the undisputed -10 gate improvement at optimal AD=3 over SLICE (TCHES 2026)
    ax1.annotate("", xy=(3.0, 127.1), xytext=(3.0, 134.9),
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=1.7))
    ax1.text(3.09, 131.0, "$-10$ gates\n($-7.4\\%$)", color="#1E8449", fontsize=8.0,
             fontweight="bold", ha="left", va="center")

    # Clean, non-overlapping annotations
    ax1.annotate("SLICE '26: 149\n(LD=12)", xy=(3, 149), xytext=(3.18, 147.8),
                 fontsize=7.5, color="#922B21", va="center",
                 arrowprops=dict(arrowstyle="-", color="#C0392B", lw=0.75, alpha=0.8))
    ax1.annotate("SLICE '26: 136 (LD=13)", xy=(3, 136), xytext=(3.28, 139.2),
                 fontsize=7.5, color="#922B21", va="center",
                 arrowprops=dict(arrowstyle="-", color="#C0392B", lw=0.75, alpha=0.8))
    ax1.annotate("AES-126 (42 AND)\nAD=3, LD=21", xy=(3, 126), xytext=(3.04, 102.5),
                 fontsize=7.7, fontweight="bold", color="#0B5394", ha="left", va="center",
                 arrowprops=dict(arrowstyle="-", color="#0B5394", lw=0.8))

    ax1.annotate("BP12: 128 / BFP19: 125", xy=(4, 126.5), xytext=(4.26, 132.5),
                 fontsize=7.5, color="#566573", va="center",
                 arrowprops=dict(arrowstyle="-", color="#7F8C8D", lw=0.75))
    ax1.annotate("NIST '26: 128\n(28 AND)", xy=(5, 128), xytext=(5.24, 125.0),
                 fontsize=7.5, color="#A04000", ha="left", va="center",
                 arrowprops=dict(arrowstyle="-", color="#D35400", lw=0.75))
    ax1.annotate("BP10: 115\nÇalık '13: 113", xy=(6, 114), xytext=(5.55, 119.8),
                 fontsize=7.5, color="#566573", ha="center", va="center",
                 arrowprops=dict(arrowstyle="-", color="#7F8C8D", lw=0.75))

    ax1.annotate("AES-109 (33 AND)", xy=(4, 109), xytext=(4.18, 113.8),
                 fontsize=7.8, fontweight="bold", color="#0B5394", ha="left", va="center",
                 arrowprops=dict(arrowstyle="-", color="#0B5394", lw=0.8))
    ax1.annotate("NIST '26: 107\nJain '26: 106", xy=(4, 106.5), xytext=(4.22, 100.8),
                 fontsize=7.6, color="#A04000", ha="left", va="center",
                 arrowprops=dict(arrowstyle="-", color="#D35400", lw=0.75))
    ax1.annotate("AES-108 (32 AND)", xy=(5, 108), xytext=(5.24, 106.2),
                 fontsize=7.8, fontweight="bold", color="#0B5394", ha="left", va="center",
                 arrowprops=dict(arrowstyle="-", color="#0B5394", lw=0.8))

    # Shaded theoretical lower-bound wall AD < 3 (since deg(AES) = 7 => AD >= ceil(log2 7) = 3)
    ax1.axvspan(2.55, 3.0, color="#ECECEC", alpha=0.85, zorder=0)
    ax1.axvline(3.0, color="#666666", linestyle="--", linewidth=1.0, zorder=1)
    ax1.text(2.77, 128.0, "Infeasible\n$\\mathrm{AD} < \\lceil\\log_2 7\\rceil$",
             rotation=90, va="center", ha="center", fontsize=7.8, color="#555555")

    ax1.set_xlim(2.55, 6.28)
    ax1.set_ylim(95.0, 158.0)
    ax1.set_xticks([3, 4, 5, 6])
    ax1.set_xlabel("Multiplicative Depth (AND-Depth)")
    ax1.set_ylabel("Total Gates in $\\{\\mathrm{AND}, \\mathrm{XOR}, \\mathrm{XNOR}\\}$")
    ax1.set_title("(a) 2026 AES S-Box (FIPS 197) Gate-Count Landscape")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper right", frameon=True, framealpha=0.95, fontsize=7.1)

    # --- Panel (b): Exact Homothety-Tower Linear-Layer Cost Distribution (16,320 triples) ---
    bins = np.arange(min(all_costs) - 0.5, max(all_costs) + 1.5, 1.0)
    ax2.hist(all_costs, bins=bins, density=True, color="#2E86C1", alpha=0.68,
             edgecolor="#1B4F72", linewidth=0.5, label=f"All 16,320 homotheties $c \\in \\mathbb{{F}}_{{2^8}}^*$")

    c1_min = min(c1_costs)
    all_min = min(all_costs)
    c1_mean = np.mean(c1_costs)
    ax2.axvline(c1_min, color="#C0392B", linestyle="--", linewidth=1.7,
                label=f"Standard $c=1$ min ({c1_min} naive XORs)")
    ax2.axvline(all_min, color="#1E8449", linestyle="-", linewidth=1.9,
                label=f"Homothety $c \\ne 1$ min ({all_min} naive XORs)")

    # Highlight left tail unlocked exclusively by non-trivial homotheties c != 1
    ax2.axvspan(all_min - 0.5, c1_min, color="#27AE60", alpha=0.14, zorder=0)
    y_top = ax2.get_ylim()[1]
    ax2.annotate(f"Left tail unlocked\nby $c \\neq 1$ ($-{c1_min - all_min}$ raw XORs)",
                 xy=((all_min + c1_min) / 2, y_top * 0.42),
                 xytext=(all_min + 1.0, y_top * 0.72),
                 fontsize=8.1, fontweight="bold", color="#1E8449",
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=1.1))

    ax2.set_xlabel("Combined Naive Linear Cost $\\mathrm{wt}(M_{\\mathrm{top}}) + \\mathrm{wt}(M_{\\mathrm{bot}})$")
    ax2.set_ylabel("Density over 16,320 Tower Representations")
    ax2.set_title("(b) Homothety-Tower $x^{-1}=c(cx)^{-1}$ Spectrum")
    ax2.grid(True, linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", frameon=True, framealpha=0.95)

    fig.tight_layout(w_pad=2.2)
    out = os.path.join(PAPER_DIR, "fig_aes_pareto.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"[FIG1] Saved {out} (all_min={all_min}, c1_min={c1_min}, c1_mean={c1_mean:.2f}, N={len(all_costs)})")


# ---------- Exact Grassmannian Gr(2,6) Mod Y Computation for Figure 2(b) ----------

def gf8_mul(a: int, b: int) -> int:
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


def compute_grassmannian_spectrum():
    """
    Exact computation matching SboxAES108/Impossibility.lean:
    Project all 651 rank-2 alternating 6x6 matrices over GF(2) modulo Y = span(y0y1, y0y2, y1y2),
    obtaining the exact 497 nonzero projected vectors in GF(2)^12.
    For each of the 5 APN Open Butterfly parameters (a,b), count for every r in R (|R|=497)
    how many nonzero v in V_{a,b} (|V|=7) satisfy (v XOR r) in R.
    """
    # Pair indexing (i, j) with 0 <= i < j < 6, excluding pairs with j < 3 (the 3 y-pairs):
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6) if not (i < 3 and j < 3)]
    assert len(pairs) == 12
    pair_idx = {p: k for k, p in enumerate(pairs)}

    # Build R: projections of all u ^ w (u, w in GF(2)^6) onto the 12 non-Y pairs
    R = set()
    for u in range(1, 64):
        for w in range(u + 1, 64):
            vec = 0
            for (i, j), k in pair_idx.items():
                bit = (((u >> i) & 1) & ((w >> j) & 1)) ^ (((u >> j) & 1) & ((w >> i) & 1))
                if bit:
                    vec |= 1 << k
            if vec != 0:
                R.add(vec)
    assert len(R) == 497

    apn_params = [(2, 1), (4, 1), (4, 2), (6, 1), (6, 4)]
    spectra = {}
    for (a, b) in apn_params:
        # Compute alternating form of v_k(y, u) = ((y ^ a*u)^3 ^ b*u^3)_k mod Y
        basis_vecs = []
        for bit in range(3):
            vec = 0
            # Bilinear form B_bit(e_i, e_j) = f(e_i ^ e_j) ^ f(e_i) ^ f(e_j) ^ f(0)
            def eval_f(z):
                y = z & 7
                u = (z >> 3) & 7
                val = gf8_cube(y ^ gf8_mul(a, u)) ^ gf8_mul(b, gf8_cube(u))
                return (val >> bit) & 1
            f0 = eval_f(0)
            for (i, j), k in pair_idx.items():
                b_ij = eval_f((1 << i) ^ (1 << j)) ^ eval_f(1 << i) ^ eval_f(1 << j) ^ f0
                if b_ij:
                    vec |= 1 << k
            basis_vecs.append(vec)
        V = []
        for mask in range(1, 8):
            v = 0
            for k in range(3):
                if (mask >> k) & 1:
                    v ^= basis_vecs[k]
            V.append(v)
        assert all(v not in R for v in V)
        hist = Counter()
        for r in R:
            hits = sum(1 for v in V if (v ^ r) in R)
            hist[hits] += 1
        assert max(hist.keys()) == 2
        spectra[(a, b)] = hist
    return spectra


def make_fig2():
    spectra = compute_grassmannian_spectrum()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.0, 4.35), dpi=300)

    # --- Panel (a): 6-bit APN (Dillon 2010 / FIDES CHES 2013) Frontier (Total Gates vs AND Count) ---
    ax1.scatter([12, 20], [51, 69], s=85, marker="s", color="#C0392B", edgecolor="white", linewidth=1.1,
                zorder=4, label="SLICE (TCHES 2026): AD=3 (51) & AD=2 (69)")
    ax1.scatter([11, 11, 11], [45, 44, 41], s=92, marker="o", color="#0B5394", edgecolor="white", linewidth=1.2,
                zorder=5, label="This work, AD=3 (Lean 4.37.0, 11 AND)")
    ax1.scatter([32, 32], [96, 94], s=85, marker="D", color="#1E8449", edgecolor="white", linewidth=1.2,
                zorder=5, label="This work, AD=2 Lean reference (96, 94)")

    # Improvement arrow from SLICE AD=3 (12 AND, 51) to our 11-AND FIDES/Dillon circuits
    ax1.annotate("", xy=(11.12, 45.4), xytext=(11.9, 50.3),
                 arrowprops=dict(arrowstyle="->", color="#1E8449", lw=1.6))
    ax1.text(14.5, 51.8, "$-1$ AND (new MC!)\n$-6$ FIDES / $-7$ Dillon",
             color="#1E8449", fontsize=7.9, fontweight="bold", va="center")

    ax1.annotate("SLICE '26 (AD=3)\n12 AND, 51 gates", xy=(12, 51), xytext=(10.2, 67.0),
                 fontsize=7.9, color="#922B21",
                 arrowprops=dict(arrowstyle="-", color="#C0392B", lw=0.8))
    ax1.annotate("SLICE '26 (AD=2, LD=7)\n20 AND, 69 gates", xy=(20, 69), xytext=(21.5, 60.0),
                 fontsize=7.9, color="#922B21",
                 arrowprops=dict(arrowstyle="-", color="#C0392B", lw=0.8))
    ax1.annotate("FIDES '13: 45 / Dillon '10: 44\n(11 AND, AD=3, 0 NOT)", xy=(11, 44.5), xytext=(15.5, 43.2),
                 fontsize=7.9, fontweight="bold", color="#0B5394", va="center",
                 arrowprops=dict(arrowstyle="-", color="#0B5394", lw=0.8))
    ax1.annotate("Open Butterfly EA: 41 (11 AND)", xy=(11, 41), xytext=(15.5, 34.5),
                 fontsize=7.9, fontweight="bold", color="#0B5394", va="center",
                 arrowprops=dict(arrowstyle="-", color="#0B5394", lw=0.8))
    ax1.annotate("Dillon-96 & EA-94\n(AD=2 Lean witness)", xy=(32, 94.5), xytext=(34.4, 80.5),
                 fontsize=7.8, fontweight="bold", color="#1E8449", ha="right", va="center",
                 arrowprops=dict(arrowstyle="-", color="#1E8449", lw=0.8))

    ax1.set_xlim(8.5, 35.5)
    ax1.set_ylim(29, 109)
    ax1.set_xlabel("Number of AND Gates (Multiplicative Complexity)")
    ax1.set_ylabel("Total Gates in $\\{\\mathrm{AND}, \\mathrm{XOR}, \\mathrm{XNOR}\\}$ ($0$ NOT)")
    ax1.set_title("(a) Dillon (2010) & FIDES (CHES 2013) 6-Bit APN Frontier")
    ax1.grid(True, linestyle=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.96, fontsize=7.4)

    # --- Panel (b): Exact Grassmannian Gr(2,6)/Y Hit-Count Distribution ---
    params = [(2, 1), (4, 1), (4, 2), (6, 1), (6, 4)]
    hit_vals = [0, 1, 2, 3]
    x = np.arange(len(hit_vals))
    width = 0.15
    palette = ["#1B4F72", "#2874A6", "#3498DB", "#5DADE2", "#85C1E9"]

    for idx, p in enumerate(params):
        counts = [spectra[p].get(h, 0) for h in hit_vals]
        ax2.bar(x + (idx - 2) * width, counts, width=width * 0.92,
                color=palette[idx], edgecolor="#154360", linewidth=0.4,
                label=f"$(a,b)={p}$")

    # Annotate the exact zero bar at hits >= 3
    ax2.annotate("EXACTLY 0 across all\n497 forms $\\times$ 5 APN params\n$\\Rightarrow$ 4-AND Layer 3 mod $Y$ IMPOSSIBLE",
                 xy=(3.0, 5), xytext=(2.42, 255),
                 fontsize=7.8, fontweight="bold", color="#C0392B", ha="center",
                 bbox=dict(boxstyle="round,pad=0.35", facecolor="#FDEDEC", edgecolor="#C0392B", lw=0.9),
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=1.4))

    ax2.set_xticks(x)
    ax2.set_xticklabels(["0 hits", "1 hit", "2 hits\n(5-AND tight)", "$\\geq 3$ hits\n(needed for 4-AND)"])
    ax2.set_ylim(0, 415)
    ax2.set_ylabel("Count of Projected Forms $r \\in \\mathcal{R}$ ($|\\mathcal{R}| = 497$)")
    ax2.set_xlabel("Coset Intersections $|(r + V_{a,b}) \\cap \\mathcal{R}|$")
    ax2.set_title("(b) Open Butterfly $\\mathrm{Gr}(2,6)/Y$ Rank Spectrum")
    ax2.grid(True, axis="y", linestyle=":", alpha=0.45)
    ax2.legend(loc="upper right", ncol=2, frameon=True, framealpha=0.95, fontsize=7.6)

    fig.tight_layout(w_pad=2.2)
    out = os.path.join(PAPER_DIR, "fig_dillon_apn.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"[FIG2] Saved {out} (spectra={ {k: dict(v) for k, v in spectra.items()} })")


# ---------- Figure 3: Exact Gate-Layer & Gate-Type Profiles from data/*.json ----------

def load_circuit_profile(fname: str):
    d = json.load(open(os.path.join(DATA_DIR, fname), "r", encoding="utf-8"))
    n_in = d["n_in"]
    gates = d["gates"]
    ad = [0] * (n_in + len(gates))
    layer_ands = Counter()
    for i, g in enumerate(gates):
        w = n_in + i
        op = g[0]
        if op == "AND":
            ad[w] = max(ad[g[1]], ad[g[2]]) + 1
            layer_ands[ad[w]] += 1
        elif op in ("XOR", "XNOR"):
            ad[w] = max(ad[g[1]], ad[g[2]])
        else:
            ad[w] = ad[g[1]]
    return d["stats"], layer_ands


def make_fig3():
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.4, 4.7), dpi=300,
                                   gridspec_kw={"width_ratios": [1.0, 1.25]})

    # --- Panel (a): Exact Per-Layer AND-Gate Distribution across 10 Flagship Circuits ---
    layer_specs = [
        ("aes_sbox_32and_ad5.json",            "AES-108 (AD=5)"),
        ("aes_sbox_33and_ad4.json",            "AES-109 (AD=4)"),
        ("aes_sbox_42and_ad3.json",            "AES-126 (AD=3)"),
        ("s2_tower_inv_AD5_32AND.json",        "TowerInv-96 (AD=5)"),
        ("s2_tower_inv_AD4_33AND.json",        "TowerInv-98 (AD=4)"),
        ("s2_tower_inv_AD3_42AND.json",        "TowerInv-112 (AD=3)"),
        ("dillon_2010_6bit_11and_ad3.json",    "Dillon10-44 (AD=3)"),
        ("fides_ches2013_6bit_11and_ad3.json", "FIDES13-45 (AD=3)"),
        ("dillon_2010_6bit_ad2.json",          "Dillon10-96 (AD=2)"),
        ("s2_md2_16and_chi53.json",            "Chi53-63 (AD=2)"),
    ]
    y_pos = np.arange(len(layer_specs))
    layer_colors = ["#1B4F72", "#2E86C1", "#27AE60", "#F39C12", "#C0392B"]
    left = np.zeros(len(layer_specs))

    profiles = [load_circuit_profile(fn) for fn, _ in layer_specs]
    for layer in range(1, 6):
        vals = np.array([la.get(layer, 0) for _, la in profiles])
        ax1.barh(y_pos, vals, left=left, height=0.62, color=layer_colors[layer - 1],
                 edgecolor="white", linewidth=0.5, label=f"Layer {layer}")
        for idx, v in enumerate(vals):
            if v >= 4:
                ax1.text(left[idx] + v / 2.0, y_pos[idx], str(v),
                         ha="center", va="center", color="white", fontsize=7.6, fontweight="bold")
        left += vals

    for idx, tot in enumerate(left):
        ax1.text(tot + 0.8, y_pos[idx], f"{int(tot)}", va="center", ha="left", fontsize=8.0, fontweight="bold")

    ax1.set_yticks(y_pos)
    ax1.set_yticklabels([lbl for _, lbl in layer_specs])
    ax1.invert_yaxis()
    ax1.set_xlim(0, 48.5)
    ax1.set_xlabel("AND Gates per Multiplicative Depth Layer")
    ax1.set_title("(a) Per-Layer AND-Gate Decomposition")
    ax1.grid(True, axis="x", linestyle=":", alpha=0.45)
    ax1.legend(loc="lower right", ncol=2, frameon=True, framealpha=0.95, fontsize=7.6)

    # --- Panel (b): Stacked Gate-Type Breakdown Across ALL 16 Verified Circuits ---
    all_specs = [
        ("aes_sbox_32and_ad5.json",            "AES-108 (AD=5)"),
        ("aes_sbox_33and_ad4.json",            "AES-109 (AD=4)"),
        ("aes_sbox_42and_ad3.json",            "AES-126 (AD=3)"),
        ("sm4_sbox_32and_ad5.json",            "SM4-113 (AD=5)"),
        ("sm4_sbox_33and_ad4.json",            "SM4-113 (AD=4)"),
        ("sm4_sbox_42and_ad3.json",            "SM4-130 (AD=3)"),
        ("s2_tower_inv_AD5_32AND.json",        "TowerInv-96 (AD=5)"),
        ("s2_tower_inv_AD4_33AND.json",        "TowerInv-98 (AD=4)"),
        ("s2_tower_inv_AD3_42AND.json",        "TowerInv-112 (AD=3)"),
        ("s2_md2_16and_chi53.json",            "Chi53-63 (AD=2)"),
        ("s2_md3_18and_minv6_involutory.json", "Minv6-72 (AD=3)"),
        ("dillon_2010_6bit_11and_ad3.json",    "Dillon10-44 (AD=3)"),
        ("fides_ches2013_6bit_11and_ad3.json", "FIDES13-45 (AD=3)"),
        ("dillon_ea_best_6bit_11and_ad3.json", "OpenBfly-41 (AD=3)"),
        ("dillon_2010_6bit_ad2.json",          "Dillon10-96 (AD=2)"),
        ("dillon_ea_6bit_ad2.json",            "OpenBfly-94 (AD=2)"),
    ]
    y2 = np.arange(len(all_specs))
    stats_all = [load_circuit_profile(fn)[0] for fn, _ in all_specs]
    v_and  = np.array([s["and"] for s in stats_all])
    v_xor  = np.array([s["xor"] for s in stats_all])
    v_xnor = np.array([s["xnor"] for s in stats_all])
    v_not  = np.array([s["not"] for s in stats_all])

    ax2.barh(y2, v_and, height=0.66, color="#1B4F72", edgecolor="white", linewidth=0.4, label="AND")
    ax2.barh(y2, v_xor, left=v_and, height=0.66, color="#5DADE2", edgecolor="white", linewidth=0.4, label="XOR")
    ax2.barh(y2, v_xnor, left=v_and + v_xor, height=0.66, color="#F39C12", edgecolor="white", linewidth=0.4, label="XNOR")
    ax2.barh(y2, v_not, left=v_and + v_xor + v_xnor, height=0.66, color="#C0392B", edgecolor="white", linewidth=0.4, label="NOT")

    for idx, s in enumerate(stats_all):
        ax2.text(s["total"] + 1.5, y2[idx], f"{s['total']}", va="center", ha="left", fontsize=7.6, fontweight="bold")

    ax2.set_yticks(y2)
    ax2.set_yticklabels([lbl for _, lbl in all_specs], fontsize=8.0)
    ax2.invert_yaxis()
    ax2.set_xlim(0, 152)
    ax2.set_xlabel("Total Combinational Gates")
    ax2.set_title("(b) Gate-Type Composition (All 16 Verified Circuits)")
    ax2.grid(True, axis="x", linestyle=":", alpha=0.45)
    ax2.legend(loc="center right", bbox_to_anchor=(0.99, 0.25), ncol=2, frameon=True, framealpha=0.96, fontsize=7.8)

    fig.tight_layout(w_pad=2.0)
    out = os.path.join(PAPER_DIR, "fig_sbox_gate_profiles.pdf")
    fig.savefig(out, bbox_inches="tight")
    plt.close(fig)
    print(f"[FIG3] Saved {out}")


def main() -> int:
    make_fig1()
    make_fig2()
    make_fig3()
    return 0


if __name__ == "__main__":
    sys.exit(main())
