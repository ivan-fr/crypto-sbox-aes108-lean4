# Formally Verified 11-AND Dillon/FIDES APN, Compact AD=3 AES, and Unconditional $\mathbb{F}_{2^4}$ Circuit Bounds (Pure-Kernel Lean 4.37.0)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0%20pure%20kernel-blue)](lean-toolchain)
[![Zero Mathlib](https://img.shields.io/badge/Mathlib-zero-brightgreen)](lakefile.toml)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20native__decide-0-brightgreen)](SboxAES108/Audit.lean)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

This repository contains the complete **100% pure-kernel Lean 4.37.0** formal verification library (`v1.1.0`), triple-independent zero-float verifiers (Python 3, strict C99, Julia), deterministic Grassmannian & affine-equivalence script (`scripts/verify_grassmannian_and_affine.py`), native 64-way bitsliced C99 throughput benchmark (`c99/bitslice_timing.c`), 16 verified circuit artifacts (`data/*.json` + `data/SHA256SUMS.txt`), and publication-grade AMS LaTeX paper (`paper/AES108_Dillon11_Sbox_Lean4.pdf`) in the standard 2-input **`{AND, XOR, XNOR}`** basis (with explicit unary `NOT` counts).

---

## Core Contributions (`v1.1.0`)

1. **11-AND Circuits for BOTH Exact Dillon (2010) and Exact FIDES (CHES 2013) + Open Butterfly EA-Class:**
   - Formally distinguishes **exact Dillon (Browning et al., 2010)** (`dillon2010Table`, `0 ↦ 0`) from **exact FIDES (Bilgin et al., CHES 2013)** (`fides2013Table`, `0 ↦ 54`), proving `S_Dillon2010(x) = S_FIDES2013(1 ⊕ M x)` (`dillon2010_eq_fides2013_affine`) with columns `M = (1, 3, 5, 8, 21, 48)` and `M⁻¹ = (1, 3, 5, 8, 20, 52)`.
   - Breaks SLICE (*TCHES 2026*)'s `12 AND / 51 gates` benchmark on **both** exact targets:
     - **Exact Dillon (2010)**: **`44` gates** (`11 AND + 33 XOR + 0 XNOR + 0 NOT`, `AD=3, LD=11`) — **−1 AND, −7 gates (−13.7%)**;
     - **Exact FIDES (CHES 2013)**: **`45` gates** (`11 AND + 32 XOR + 2 XNOR + 0 NOT`, `AD=3, LD=14`) — **−1 AND, −6 gates (−11.8%)**;
     - **Open Butterfly EA-class**: **`41` gates** (`11 AND + 30 XOR`, `AD=3, LD=11`).
   - Backed by our pure-kernel **Grassmannian $\mathrm{Gr}(2,6)/Y$ tightness theorem** (`dillon_gr26_4and_impossible`), proving across all 497 projected rank-2 forms and all 5 APN Open Butterfly parameter pairs that Layer 3 requires at least 5 ANDs **within the Open Butterfly modulo-$Y$ decomposition** (global 10-AND impossibility over arbitrary circuits remains open).
2. **Unconditional General-Circuit Impossibility of 5-AND Depth-2 $\mathbb{F}_{2^4}$ Inversion:**
   - Proves **`gf16_5and_ad2_impossible_general`** directly for **every** arbitrary well-formed 4-bit circuit `c` over `{AND, XOR, XNOR, NOT}` with `c.andDepth ≤ 2` and `c.countAnd ≤ 5` (zero external dimension hypotheses!), paired with our explicit certified **6-AND depth-2** $\mathbb{F}_{2^4}$ inverter (`gf16_6and_ad2_correct`).
3. **Compact Optimal `AD = 3` AES S-Box (`126` Gates, `0 NOT`) + Complete 2026 AES Frontier:**
   - At degree-optimal `AD = 3`, **`AES-126`** (`42 AND + 82 XOR + 2 XNOR + 0 NOT`, `LD=21`) uses **−10 gates (−7.35%)** fewer than SLICE (*TCHES 2026*)'s `136`-gate (`LD=13`) and `149`-gate (`LD=12`) AD=3 circuits, while trading off higher total logic depth.
   - Alongside `AES-108` (`32 AND`, `AD=5, LD=28`) and `AES-109` (`33 AND`, `AD=4, LD=26`), we report the full 2026 AES literature transparently below (explicitly noting that Swapnil Jain 2026's `106`-gate circuit and the NIST Circuit Complexity Inventory 2026's `107`-gate and `28 AND` circuits achieve lower unconstrained total gates / AND counts).
4. **SM4, Involutory Tower, and Ultra-Low-Depth Masking S-Boxes:**
   - Complete Lean 4.37.0 verification of all 16 circuits in `data/` (explicitly noting `1 NOT` / `2 NOT` on `sm4_sbox_32and_ad5` / `sm4_sbox_33and_ad4` and `0 NOT` on all other 14 circuits).
   - *Masking caveat:* low AND-depth and low AND-count facilitate masked latency and randomness budgets, but a combinational circuit does **not** by itself constitute a side-channel security proof (e.g., against glitches/probing without verified masking gadgets and registers).

---

## Complete 2026 AES S-Box Comparison (`{AND, XOR, XNOR}` Basis)

| Reference / Circuit | Total | AND | AD | LD | NOT | Notes |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| Boyar–Peralta (SEA 2010) | 115 | 32 | 6 | 28 | 0 | Classic tower-field SLP |
| Çalık (2013) | 113 | 32 | 6 | 27 | 0 | Tower-field linear optimization |
| Boyar–Peralta (IFIP SEC 2012) | 128 | 34 | 4 | 16 | 0 | Depth-16 low-latency circuit |
| Boyar–Find–Peralta (2019) | 125 | 34 | 4 | 16 | 0 | Improved depth-16 circuit |
| SLICE (*TCHES 2026*) | 136 | 42 | 3 | 13 | 0 | Low-LD AD=3 circuit |
| SLICE (*TCHES 2026*) | 149 | 42 | 3 | 12 | 0 | Minimum-LD AD=3 circuit |
| NIST Circuit Complexity Inventory (2026) | 128 | **28** | 5 | 20 | 0 | Minimum known AES AND count |
| NIST Circuit Complexity Inventory (2026) | 107 | 33 | 4 | 20 | 0 | Sub-108 AD=4 inventory circuit |
| Swapnil Jain (2026) | **106** | 34 | 4 | 24 | 0 | Lowest known total gate count |
| **`aes_sbox_32and_ad5.json`** (Lean 4) | 108 | 32 | 5 | 28 | 0 | Homothety-Tower (`0 NOT`, Lean 4) |
| **`aes_sbox_33and_ad4.json`** (Lean 4) | 109 | 33 | 4 | 26 | 0 | 6-AND $\mathbb{F}_{2^4}$ core (`0 NOT`, Lean 4) |
| **`aes_sbox_42and_ad3.json`** (Lean 4) | **126** | 42 | **3** | 21 | 0 | **−10 gates vs SLICE AD=3** (`0 NOT`, Lean 4) |

---

## Complete 6-Bit APN (Dillon 2010 / FIDES CHES 2013) Comparison

| Target S-Box | Reference / Circuit | Total | AND | XOR | XNOR | NOT | AD | LD |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Exact FIDES (CHES 2013) | SLICE (*TCHES 2026*) | 51 | 12 | 39 | 0 | 0 | 3 | 10 |
| Exact FIDES (CHES 2013) | SLICE (*TCHES 2026*) | **69** | **20** | 49 | 0 | 0 | **2** | **7** |
| **Exact FIDES (CHES 2013)** | **`fides_ches2013_6bit_11and_ad3.json`** (Lean 4) | **45** | **11** | 32 | 2 | 0 | 3 | 14 |
| **Exact Dillon (2010)** | **`dillon_2010_6bit_11and_ad3.json`** (Lean 4) | **44** | **11** | 33 | 0 | 0 | 3 | 11 |
| **Open Butterfly EA-class** | **`dillon_ea_best_6bit_11and_ad3.json`** (Lean 4) | **41** | **11** | 30 | 0 | 0 | 3 | 11 |
| Exact Dillon (2010) | `dillon_2010_6bit_ad2.json` (Lean 4 ref. witness) | 96 | 32 | 64 | 0 | 0 | 2 | 16 |
| Open Butterfly EA-class | `dillon_ea_6bit_ad2.json` (Lean 4 ref. witness) | 94 | 32 | 62 | 0 | 0 | 2 | 16 |

---

## Measured 64-Way Bitsliced C99 Throughput (`c99/bitslice_timing.c`)

Compiled with `gcc -std=c99 -O3 -Wall -Wextra -Werror` on Apple M5 (`arm64`), serial data-dependent 64-way `uint64_t` bitslicing (`320,000,000` S-box evaluations per circuit, exhaustively self-verified on all $2^n$ inputs before timing):

| Circuit | Gates | AND | AD | LD | Latency (ns/eval) | Throughput (M-Sboxes/s) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `AES-108` (`aes_sbox_32and_ad5`) | 108 | 32 | 5 | 28 | 0.227 | 4,398.93 |
| `AES-109` (`aes_sbox_33and_ad4`) | 109 | 33 | 4 | 26 | 0.220 | 4,547.39 |
| `AES-126` (`aes_sbox_42and_ad3`) | 126 | 42 | 3 | 21 | 0.200 | 5,002.58 |
| `Dillon-44` (`dillon_2010_6bit_11and_ad3`) | 44 | 11 | 3 | 11 | 0.137 | 7,308.94 |
| `FIDES-45` (`fides_ches2013_6bit_11and_ad3`) | 45 | 11 | 3 | 14 | 0.134 | 7,447.40 |
| `OpenButterfly-41` (`dillon_ea_best_6bit_11and_ad3`) | 41 | 11 | 3 | 11 | 0.129 | 7,741.06 |

---

## Independent Verification Instructions

### 1. Pure-Kernel Lean 4.37.0 Build & Axiom Audit
Requires `elan` with `leanprover/lean4:v4.37.0` (zero Mathlib download!):
```bash
lake build
lake env lean SboxAES108/Audit.lean
```
All 13 audited theorems (including `gf16_5and_ad2_impossible_general`, `dillon2010_eq_fides2013_affine`, and `fides2013_is_apn`) depend **strictly** on standard Lean axioms `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`/`maxRecDepth` overrides.

### 2. Triple-Independent Zero-Float Verifiers & Reproducible Scripts
```bash
# Verifier 1: Python 3 stdlib (SHA-256, 2^n eval, DDT, FWHT, ANF, and bit-for-bit JSON <-> Lean sync)
python3 python/verify_sboxes.py

# Deterministic Grassmannian Gr(2,6)/Y spectrum & Dillon 2010 <-> FIDES CHES 2013 affine equivalence
python3 scripts/verify_grassmannian_and_affine.py

# Verifier 2: Strict C99 (-Wall -Wextra -Werror)
gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_sboxes c99/verify_sboxes.c
./c99/verify_sboxes

# Verifier 3: Pure Julia stdlib (SHA + zero floats)
julia --startup-file=no julia/verify_sboxes.jl

# 64-Way Bitsliced C99 Throughput Benchmark
gcc -std=c99 -O3 -Wall -Wextra -Werror -o c99/bitslice_timing c99/bitslice_timing.c
./c99/bitslice_timing
```

### 3. Paper Compilation & Figure Reproduction
```bash
python3 paper/generate_figures.py
cd paper && pdflatex AES108_Dillon11_Sbox_Lean4.tex && pdflatex AES108_Dillon11_Sbox_Lean4.tex
```

## License
MIT License — see [LICENSE](LICENSE).
