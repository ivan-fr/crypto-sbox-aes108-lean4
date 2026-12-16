import SboxAES108.Main

/-!
# Pure-Kernel Axiom Audit (`#print axioms`)

Every master theorem MUST depend strictly on a subset of Lean's standard
foundational axioms `[propext, Classical.choice, Quot.sound]` — with ZERO
`sorryAx`, ZERO `Lean.ofReduceBool`, ZERO `Lean.trustCompiler`, and ZERO
custom axioms.
-/

#print axioms SboxAES108.master_aes_records
#print axioms SboxAES108.master_dillon_apn_records
#print axioms SboxAES108.master_sm4_records
#print axioms SboxAES108.master_custom_masking_records
#print axioms SboxAES108.master_impossibility_theorems
#print axioms SboxAES108.gf16_5and_ad2_impossible_general
#print axioms SboxAES108.gf16_5and_ad2_impossible
#print axioms SboxAES108.dillon_gr26_4and_impossible
#print axioms SboxAES108.dillon2010_eq_fides2013_affine
#print axioms SboxAES108.fides2013_is_apn
#print axioms SboxAES108.Circuit.evalSlice_sound
#print axioms SboxAES108.aesSbox_eq_fips197Table
#print axioms SboxAES108.sm4Sbox_eq_gbt32907Table
