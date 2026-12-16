# Formally Verified 2026 Cryptographic S-Box World Records (Pure-Kernel Lean 4.37.0)

[![Lean 4.37.0](https://img.shields.io/badge/Lean-v4.37.0%20pure%20kernel-blue)](lean-toolchain)
[![Zero Mathlib](https://img.shields.io/badge/Mathlib-zero-brightgreen)](lakefile.toml)
[![Zero Sorry](https://img.shields.io/badge/sorry%20%2F%20native__decide-0-brightgreen)](SboxAES108/Audit.lean)

**Author:** Ivan Bešević (Independent Researcher, ORCID: [0009-0004-4124-1465](https://orcid.org/0009-0004-4124-1465))

This repository contains the complete **100% pure-kernel Lean 4.37.0** formal verification library, triple-independent zero-float verifiers (Python 3, strict C99, Julia), verified circuit artifacts (`data/*.json` + `data/SHA256SUMS.txt`), and publication-grade AMS LaTeX paper (`paper/AES108_Dillon11_Sbox_Lean4.pdf`) for a new family of 2026 combinational circuit world records in the standard 2-input **`{AND, XOR, XNOR}`** basis.

---

## Verified 2026 Flagship Records

| Target S-Box | Published SOTA (`{AND, XOR, XNOR}`) | **Verified 2026 Record** | Improvement | Lean 4 Artifact |
| :--- | :--- | :--- | :--- | :--- |
| **AES S-box (FIPS 197)** — min gates | `113` gates (`32 AND`, AD=5, Boyar–Peralta 2012) | **`108` gates** (`32 AND + 73 XOR + 3 XNOR + 0 NOT`, `AD=5, LD=28`) | **−5 gates (−4.4%)**, `0 NOT` | `SboxAES108/Records/Aes108.lean` |
| **AES S-box (FIPS 197)** — strict `AD=4` | `128` gates (`34 AND`, AD=4, Boyar–Peralta 2012) | **`109` gates** (`33 AND + 73 XOR + 3 XNOR + 0 NOT`, `AD=4, LD=26`) | **−1 AND, −19 total gates** | `SboxAES108/Records/Aes109Ad4.lean` |
| **AES S-box (FIPS 197)** — optimal `AD=3` | `42 AND` tower baseline | **`126` gates** (`42 AND + 82 XOR + 2 XNOR + 0 NOT`, `AD=3, LD=21`) | Optimal `AD=3`, `0 NOT` | `SboxAES108/Records/Aes126Ad3.lean` |
| **Exact FIDES / Dillon 6-bit APN** (`δ=2, NL=24`) | `51` gates (`12 AND + 39 XOR`, SLICE *TCHES 2026*) | **`44` gates** (`11 AND + 33 XOR`, `AD=3, LD=11`, `0 XNOR, 0 NOT`) | **−1 AND (new MC!), −7 gates (−13.7%)** | `SboxAES108/Records/Dillon11And.lean` |
| **Dillon EA-class 6-bit APN** (`δ=2, NL=24`) | `12 AND` (Open Butterfly, *CRYPTO 2016*) | **`41` gates** (`11 AND + 30 XOR`, `AD=3, LD=11`) | **−1 AND (new MC!)**, 41 total | `SboxAES108/Records/Dillon11And.lean` |
| **Exact FIDES / Dillon 6-bit APN** — `AD=2` | None published | **`96` gates** (`32 AND + 64 XOR`, `AD=2`) & **`94` gates** (EA $H_{2,1}$) | **First explicit optimal `AD=2`** | `SboxAES108/Records/DillonAd2.lean` |
| **SM4 S-box (`GB/T 32907-2016`)** | `115` gates (`32 AND + 83 XOR`) | **`113` gates** (`AD=5, 32 AND`), **`113` gates** (`AD=4, 33 AND`), **`130`** (`AD=3, 0 NOT`) | Compact AD=5/4/3 frontier | `SboxAES108/Records/Sm4.lean` |
| **8-bit Optimal Involutory** (`δ=4, NL=112, deg=7`) | — | **`96`** (`AD=5`), **`98`** (`AD=4`), **`112`** (`AD=3, LD=11`) — all involutory | Sub-100-gate involutory AES-strength | `SboxAES108/Records/TowerInvolutory.lean` |
| **8-bit Ultra-Low-Depth Masking S-boxes** | Bilgin *ToSC 2020* (`AD=3, δ=16, NL=96`) | **`63` gates** (`16 AND, AD=2, δ=10, NL=96`) & **`72` gates** (`18 AND, AD=3, involutory`) | Stronger `δ=10` at strict `AD=2` / `AD=3` | `SboxAES108/Records/CustomLowAd*.lean` |

### Pure-Kernel Impossibility Theorems (`SboxAES108/Impossibility.lean`)
1. **`gf16_5and_ad2_impossible`**: Exhaustively proves that **no 5-AND $\mathbb{F}_{2^4}$ inverter can have AND-depth $\le 2$** (complementing our exact **6-AND depth-2** $\mathbb{F}_{2^4}$ inverter `gf16_6and_ad2_correct`).
2. **`dillon_gr26_4and_impossible`**: Exhaustively proves over all 497 nonzero projected rank-2 alternating forms of $\mathrm{Gr}(2,6)/Y$ across all 5 APN Open Butterfly parameters that **4-AND Layer 3 is impossible** ($\max\text{ coset hits} = 2$), certifying that 5-AND Layer 3 (`11 AND` total) is tight.

---

## Independent Verification Instructions

### 1. Pure-Kernel Lean 4.37.0 Build & Axiom Audit
Requires `elan` with `leanprover/lean4:v4.37.0` (zero Mathlib download!).
```bash
lake build
lake env lean SboxAES108/Audit.lean
```
Every master theorem depends **strictly** on standard Lean axioms `[propext, Classical.choice, Quot.sound]` — zero `sorryAx`, zero `Lean.ofReduceBool`, zero `native_decide`, zero `maxHeartbeats`/`maxRecDepth` overrides.

### 2. Triple-Independent Zero-Float Verifiers
```bash
# Verifier 1: Python 3 stdlib (checks SHA-256, 2^n eval, DDT, FWHT, ANF, and bit-for-bit JSON <-> Lean sync)
python3 python/verify_sboxes.py

# Verifier 2: Strict C99 (-Wall -Wextra -Werror)
gcc -std=c99 -O2 -Wall -Wextra -Werror -o c99/verify_sboxes c99/verify_sboxes.c
./c99/verify_sboxes

# Verifier 3: Pure Julia stdlib (SHA + zero floats)
julia --startup-file=no julia/verify_sboxes.jl
```

### 3. Paper Compilation & Figure Reproduction
```bash
python3 paper/generate_figures.py
cd paper && pdflatex AES108_Dillon11_Sbox_Lean4.tex && pdflatex AES108_Dillon11_Sbox_Lean4.tex
```

---

## Basis Clarification & Scholarly Attribution
All gate counts are strictly in the 2-input combinational **`{AND, XOR, XNOR}`** basis (with unary `NOT` explicitly reported and equal to `0` on all AES, Dillon, Tower-Involutory, and custom masking circuits), directly matching Boyar–Peralta (2012)'s 113-gate AES basis. Richer ASIC standard-cell libraries (`NAND/NOR/MUX`, e.g., Maximov–Ekdahl *TCHES 2019*) and pure logic-depth minimization (`LD=12`, SLICE *TCHES 2026*) target different bases/metrics; see Section 7 of `paper/AES108_Dillon11_Sbox_Lean4.pdf` for complete scholarly attribution and open problems.

## License
MIT License — see [LICENSE](LICENSE).
