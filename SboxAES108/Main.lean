import SboxAES108.Circuit
import SboxAES108.Standards
import SboxAES108.SwarVerify
import SboxAES108.CryptoProps
import SboxAES108.Impossibility
import SboxAES108.Records.Aes108
import SboxAES108.Records.Aes109Ad4
import SboxAES108.Records.Aes126Ad3
import SboxAES108.Records.Dillon11And
import SboxAES108.Records.Fides11And
import SboxAES108.Records.DillonAd2
import SboxAES108.Records.Sm4
import SboxAES108.Records.TowerInvolutory
import SboxAES108.Records.CustomLowAd2
import SboxAES108.Records.CustomLowAd3Inv

/-!
# Master Theorem Suite: 2026 Cryptographic S-Box World Records (Pure-Kernel Lean 4.37.0)

Combines all 16 flagship circuit verifications, exact Dillon (2010) ↔ FIDES (CHES 2013)
affine equivalence, and both mathematical impossibility theorems (including the unconditional
general-circuit theorem `gf16_5and_ad2_impossible_general`) into clean, top-level master
theorems with zero `sorry`, zero `native_decide`, and strictly standard Lean axioms.
-/

namespace SboxAES108

/-- **Master Theorem 1 — AES S-Box (FIPS 197) World-Record Suite (`108` @ AD=5, `109` @ AD=4, `126` @ AD=3)**:
    All three circuits are valid DAGs with `0 NOT` gates, compute the exact FIPS 197 AES S-box
    on all 256 inputs (matching both algebraic $\mathbb{F}_{2^8}$ inversion + affine map AND
    FIPS 197 Table 7), and satisfy `Bijective`, `DiffUniform 4`, `Nonlinearity 112`, `AlgDegree 7`. -/
theorem master_aes_records :
    (aes108Circuit.wf = true ∧ aes108Circuit.totalGates = 108 ∧ aes108Circuit.countAnd = 32 ∧
      aes108Circuit.countXor = 73 ∧ aes108Circuit.countXnor = 3 ∧ aes108Circuit.countNot = 0 ∧
      aes108Circuit.andDepth = 5 ∧ aes108Circuit.logicDepth = 28 ∧
      (∀ x : BitVec 8, aes108Circuit.evalBitVec 8 x = aesSbox x)) ∧
    (aes109Ad4Circuit.wf = true ∧ aes109Ad4Circuit.totalGates = 109 ∧ aes109Ad4Circuit.countAnd = 33 ∧
      aes109Ad4Circuit.countXor = 73 ∧ aes109Ad4Circuit.countXnor = 3 ∧ aes109Ad4Circuit.countNot = 0 ∧
      aes109Ad4Circuit.andDepth = 4 ∧ aes109Ad4Circuit.logicDepth = 26 ∧
      (∀ x : BitVec 8, aes109Ad4Circuit.evalBitVec 8 x = aesSbox x)) ∧
    (aes126Ad3Circuit.wf = true ∧ aes126Ad3Circuit.totalGates = 126 ∧ aes126Ad3Circuit.countAnd = 42 ∧
      aes126Ad3Circuit.countXor = 82 ∧ aes126Ad3Circuit.countXnor = 2 ∧ aes126Ad3Circuit.countNot = 0 ∧
      aes126Ad3Circuit.andDepth = 3 ∧ aes126Ad3Circuit.logicDepth = 21 ∧
      (∀ x : BitVec 8, aes126Ad3Circuit.evalBitVec 8 x = aesSbox x)) ∧
    (Bijective aesSbox ∧ DiffUniform aesSbox 4 ∧ Nonlinearity aesSbox 112 ∧ AlgDegree aesSbox 7) := by
  refine ⟨?_, ?_, ?_, aesSbox_bijective, aesSbox_diffUniform_4, aesSbox_nonlinearity_112, aesSbox_algDegree_7⟩
  · rcases aes108_metrics with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, aes108_correct⟩
  · rcases aes109Ad4_metrics with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, aes109Ad4_correct⟩
  · rcases aes126Ad3_metrics with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, aes126Ad3_correct⟩

/-- **Master Theorem 2 — Dillon (2010), Exact FIDES (CHES 2013), and Open Butterfly 6-Bit APN Suite**:
    - Exact Dillon (2010): `44` gates (`11 AND + 33 XOR`, `AD=3, LD=11`, `0 NOT`) and `96` gates (`AD=2`, `32 AND`)
    - Exact FIDES (CHES 2013): `45` gates (`11 AND + 32 XOR + 2 XNOR`, `AD=3, LD=14`, `0 NOT`)
    - Open Butterfly EA-class: `41` gates (`11 AND + 30 XOR`, `AD=3, LD=11`) and `94` gates (`AD=2`, `32 AND`)
    - Exact affine equivalence `dillon2010Table x = fides2013Table (fidesAffineA x)` and APN certification. -/
theorem master_dillon_apn_records :
    (dillon2010_11Circuit.wf = true ∧ dillon2010_11Circuit.totalGates = 44 ∧
      dillon2010_11Circuit.countAnd = 11 ∧ dillon2010_11Circuit.countNot = 0 ∧
      dillon2010_11Circuit.andDepth = 3 ∧
      (∀ x : BitVec 6, dillon2010_11Circuit.evalBitVec 6 x = dillon2010Table x) ∧
      DiffUniform (dillon2010_11Circuit.evalBitVec 6) 2 ∧ Nonlinearity (dillon2010_11Circuit.evalBitVec 6) 24) ∧
    (fidesChes2013_11Circuit.wf = true ∧ fidesChes2013_11Circuit.totalGates = 45 ∧
      fidesChes2013_11Circuit.countAnd = 11 ∧ fidesChes2013_11Circuit.countNot = 0 ∧
      fidesChes2013_11Circuit.andDepth = 3 ∧
      (∀ x : BitVec 6, fidesChes2013_11Circuit.evalBitVec 6 x = fides2013Table x) ∧
      DiffUniform (fidesChes2013_11Circuit.evalBitVec 6) 2 ∧ Nonlinearity (fidesChes2013_11Circuit.evalBitVec 6) 24) ∧
    (dillonEa11Circuit.wf = true ∧ dillonEa11Circuit.totalGates = 41 ∧
      dillonEa11Circuit.countAnd = 11 ∧ dillonEa11Circuit.andDepth = 3 ∧
      Bijective (dillonEa11Circuit.evalBitVec 6) ∧ DiffUniform (dillonEa11Circuit.evalBitVec 6) 2 ∧
      Nonlinearity (dillonEa11Circuit.evalBitVec 6) 24 ∧ AlgDegree (dillonEa11Circuit.evalBitVec 6) 4) ∧
    (dillon2010Ad2Circuit.wf = true ∧ dillon2010Ad2Circuit.totalGates = 96 ∧
      dillon2010Ad2Circuit.countAnd = 32 ∧ dillon2010Ad2Circuit.andDepth = 2 ∧
      (∀ x : BitVec 6, dillon2010Ad2Circuit.evalBitVec 6 x = dillon2010Table x)) ∧
    (dillonEaAd2Circuit.wf = true ∧ dillonEaAd2Circuit.totalGates = 94 ∧
      dillonEaAd2Circuit.countAnd = 32 ∧ dillonEaAd2Circuit.andDepth = 2 ∧
      Bijective (dillonEaAd2Circuit.evalBitVec 6) ∧ DiffUniform (dillonEaAd2Circuit.evalBitVec 6) 2 ∧
      Nonlinearity (dillonEaAd2Circuit.evalBitVec 6) 24 ∧ AlgDegree (dillonEaAd2Circuit.evalBitVec 6) 4) ∧
    (∀ x : BitVec 6, dillon2010Table x = fides2013Table (fidesAffineA x)) ∧
    (Bijective fides2013Table ∧ DiffUniform fides2013Table 2 ∧
      Nonlinearity fides2013Table 24 ∧ AlgDegree fides2013Table 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, dillon2010_eq_fides2013_affine, fides2013_is_apn⟩
  · rcases dillon2010_11_metrics with ⟨h1, h2, h3, _, _, h6, h7, _⟩
    rcases dillon2010_11_crypto with ⟨_, hd, hnl, _⟩
    exact ⟨h1, h2, h3, h6, h7, dillon2010_11_correct, hd, hnl⟩
  · rcases fidesChes2013_11_metrics with ⟨h1, h2, h3, _, _, h6, h7, _⟩
    rcases fidesChes2013_11_crypto with ⟨_, hd, hnl, _⟩
    exact ⟨h1, h2, h3, h6, h7, fidesChes2013_11_correct, hd, hnl⟩
  · rcases dillonEa11_metrics with ⟨h1, h2, h3, _, _, _, h7, _⟩
    rcases dillonEa11_crypto with ⟨hb, hd, hnl, hdeg⟩
    exact ⟨h1, h2, h3, h7, hb, hd, hnl, hdeg⟩
  · rcases dillon2010Ad2_metrics with ⟨h1, h2, h3, _, _, _, h7, _⟩
    exact ⟨h1, h2, h3, h7, dillon2010Ad2_correct⟩
  · rcases dillonEaAd2_metrics with ⟨h1, h2, h3, _, _, _, h7, _⟩
    rcases dillonEaAd2_crypto with ⟨hb, hd, hnl, hdeg⟩
    exact ⟨h1, h2, h3, h7, hb, hd, hnl, hdeg⟩

/-- **Master Theorem 3 — GB/T 32907-2016 SM4 S-Box Suite (`113` @ AD=5, `113` @ AD=4, `130` @ AD=3)**. -/
theorem master_sm4_records :
    (sm4Ad5Circuit.wf = true ∧ sm4Ad5Circuit.totalGates = 113 ∧ sm4Ad5Circuit.countAnd = 32 ∧ sm4Ad5Circuit.andDepth = 5 ∧
      (∀ x : BitVec 8, sm4Ad5Circuit.evalBitVec 8 x = sm4Sbox x)) ∧
    (sm4Ad4Circuit.wf = true ∧ sm4Ad4Circuit.totalGates = 113 ∧ sm4Ad4Circuit.countAnd = 33 ∧ sm4Ad4Circuit.andDepth = 4 ∧
      (∀ x : BitVec 8, sm4Ad4Circuit.evalBitVec 8 x = sm4Sbox x)) ∧
    (sm4Ad3Circuit.wf = true ∧ sm4Ad3Circuit.totalGates = 130 ∧ sm4Ad3Circuit.countAnd = 42 ∧ sm4Ad3Circuit.andDepth = 3 ∧
      sm4Ad3Circuit.countNot = 0 ∧ (∀ x : BitVec 8, sm4Ad3Circuit.evalBitVec 8 x = sm4Sbox x)) ∧
    (Bijective sm4Sbox ∧ DiffUniform sm4Sbox 4 ∧ Nonlinearity sm4Sbox 112 ∧ AlgDegree sm4Sbox 7) := by
  refine ⟨?_, ?_, ?_, sm4Sbox_bijective, sm4Sbox_diffUniform_4, sm4Sbox_nonlinearity_112, sm4Sbox_algDegree_7⟩
  · rcases sm4Ad5_metrics with ⟨h1, h2, h3, _, _, _, h7, _⟩; exact ⟨h1, h2, h3, h7, sm4Ad5_correct⟩
  · rcases sm4Ad4_metrics with ⟨h1, h2, h3, _, _, _, h7, _⟩; exact ⟨h1, h2, h3, h7, sm4Ad4_correct⟩
  · rcases sm4Ad3_metrics with ⟨h1, h2, h3, _, _, h6, h7, _⟩; exact ⟨h1, h2, h3, h7, h6, sm4Ad3_correct⟩

/-- **Master Theorem 4 — 8-Bit Optimal Involutory & Ultra-Low-AD2/AD3 Masking S-Boxes**. -/
theorem master_custom_masking_records :
    (towerInvAd5Circuit.totalGates = 96 ∧ towerInvAd5Circuit.countAnd = 32 ∧ towerInvAd5Circuit.andDepth = 5 ∧
      Involutory (towerInvAd5Circuit.evalBitVec 8) ∧ DiffUniform (towerInvAd5Circuit.evalBitVec 8) 4 ∧
      Nonlinearity (towerInvAd5Circuit.evalBitVec 8) 112 ∧ AlgDegree (towerInvAd5Circuit.evalBitVec 8) 7) ∧
    (towerInvAd4Circuit.totalGates = 98 ∧ towerInvAd4Circuit.countAnd = 33 ∧ towerInvAd4Circuit.andDepth = 4 ∧
      Involutory (towerInvAd4Circuit.evalBitVec 8) ∧ DiffUniform (towerInvAd4Circuit.evalBitVec 8) 4 ∧
      Nonlinearity (towerInvAd4Circuit.evalBitVec 8) 112 ∧ AlgDegree (towerInvAd4Circuit.evalBitVec 8) 7) ∧
    (towerInvAd3Circuit.totalGates = 112 ∧ towerInvAd3Circuit.countAnd = 42 ∧ towerInvAd3Circuit.andDepth = 3 ∧
      towerInvAd3Circuit.logicDepth = 11 ∧ Involutory (towerInvAd3Circuit.evalBitVec 8) ∧
      DiffUniform (towerInvAd3Circuit.evalBitVec 8) 4 ∧ Nonlinearity (towerInvAd3Circuit.evalBitVec 8) 112 ∧
      AlgDegree (towerInvAd3Circuit.evalBitVec 8) 7) ∧
    (customAd2Chi53Circuit.totalGates = 63 ∧ customAd2Chi53Circuit.countAnd = 16 ∧ customAd2Chi53Circuit.andDepth = 2 ∧
      Bijective (customAd2Chi53Circuit.evalBitVec 8) ∧ DiffUniform (customAd2Chi53Circuit.evalBitVec 8) 10 ∧
      Nonlinearity (customAd2Chi53Circuit.evalBitVec 8) 96 ∧ AlgDegree (customAd2Chi53Circuit.evalBitVec 8) 4) ∧
    (customAd3Minv6Circuit.totalGates = 72 ∧ customAd3Minv6Circuit.countAnd = 18 ∧ customAd3Minv6Circuit.andDepth = 3 ∧
      Involutory (customAd3Minv6Circuit.evalBitVec 8) ∧ DiffUniform (customAd3Minv6Circuit.evalBitVec 8) 10 ∧
      Nonlinearity (customAd3Minv6Circuit.evalBitVec 8) 96 ∧ AlgDegree (customAd3Minv6Circuit.evalBitVec 8) 6) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rcases towerInvAd5_metrics with ⟨_, h2, h3, _, _, _, h7, _⟩
    rcases towerInvAd5_crypto with ⟨_, hi, hd, hnl, hdeg⟩
    exact ⟨h2, h3, h7, hi, hd, hnl, hdeg⟩
  · rcases towerInvAd4_metrics with ⟨_, h2, h3, _, _, _, h7, _⟩
    rcases towerInvAd4_crypto with ⟨_, hi, hd, hnl, hdeg⟩
    exact ⟨h2, h3, h7, hi, hd, hnl, hdeg⟩
  · rcases towerInvAd3_metrics with ⟨_, h2, h3, _, _, _, h7, h8⟩
    rcases towerInvAd3_crypto with ⟨_, hi, hd, hnl, hdeg⟩
    exact ⟨h2, h3, h7, h8, hi, hd, hnl, hdeg⟩
  · rcases customAd2Chi53_metrics with ⟨_, h2, h3, _, _, _, h7, _⟩
    rcases customAd2Chi53_crypto with ⟨hb, hd, hnl, hdeg⟩
    exact ⟨h2, h3, h7, hb, hd, hnl, hdeg⟩
  · rcases customAd3Minv6_metrics with ⟨_, h2, h3, _, _, _, h7, _⟩
    rcases customAd3Minv6_crypto with ⟨_, hi, hd, hnl, hdeg⟩
    exact ⟨h2, h3, h7, hi, hd, hnl, hdeg⟩

/-- **Master Theorem 5 — Algebraic Constructive & Unconditional Impossibility Theorems**:
    1. 6-AND depth-2 $\mathbb{F}_{2^4}$ inverter exists and is certified exact.
    2. **Unconditional General-Circuit Impossibility** (`gf16_5and_ad2_impossible_general`):
       NO well-formed 4-bit circuit over `{AND, XOR, XNOR, NOT}` with `andDepth ≤ 2` and
       `countAnd ≤ 5` can compute `gf16InvStd`.
    3. Exhaustive Grassmannian $Gr(2, 6)/Y$ coset bound across all 5 APN Open Butterfly parameters
       (implying `dillon_gr26_4and_impossible`). -/
theorem master_impossibility_theorems :
    (gf16Inv6AndAd2.countAnd = 6 ∧ gf16Inv6AndAd2.andDepth = 2 ∧
      (∀ x : BitVec 4, gf16TowerToStd (gf16Inv6AndAd2.evalBitVec 4 x) = gf16InvStd (gf16TowerToStd x))) ∧
    (∀ c : Circuit, c.nIn = 4 → c.nOut = 4 → c.wf = true → c.andDepth ≤ 2 → c.countAnd ≤ 5 →
      ¬ (∀ x : BitVec 4, c.evalBitVec 4 x = gf16InvStd x)) ∧
    (([(2,1), (4,1), (4,2), (6,1), (6,4)] : List (Nat × Nat)).all (fun (a, b) => checkGr26No4And a b) = true) :=
  ⟨⟨gf16_6and_ad2_metrics.2.1, gf16_6and_ad2_metrics.2.2, gf16_6and_ad2_correct.1⟩,
   gf16_5and_ad2_impossible_general,
   dillon_gr26_all5_max2_hits⟩

end SboxAES108
