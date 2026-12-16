import SboxAES108.Circuit

/-!
# Algebraic Cryptographic S-Box Standards in Pure-Kernel Lean 4.37.0

Defines:
1. Exact finite-field multiplication `gf256Mul` in $\mathbb{F}_{2^8} = \mathbb{F}_2[x]/(p(x))$
   for $p_{\mathrm{AES}}(x) = x^8+x^4+x^3+x+1$ (`0x11b`) and
   $p_{\mathrm{SM4}}(x) = x^8+x^7+x^6+x^5+x^4+x^2+1$ (`0x1f5`), together with
   pure-kernel proofs of the field laws (`comm`, `assoc`, `distrib`, `mul_inv`,
   `inv_unique`, `inv_mul`).
2. **FIPS 197 AES S-box** (`aesSbox`) defined algebraically from $\mathbb{F}_{2^8}$
   inversion (`aesInv`, proved to be the unique inverse in $\mathbb{F}_2[x]/(0\mathrm{x11b})$)
   + standard affine map (`0x63`), proved bit-for-bit equal to FIPS 197 Table 7.
3. **GB/T 32907-2016 SM4 S-box** (`sm4Sbox`) defined algebraically from
   $\mathbb{F}_{2^8}$ inversion mod `0x1f5` + double affine map (`0xd3`), proved
   bit-for-bit equal to GB/T 32907 AND explicitly affine-equivalent to `aesInv`.
4. **Exact Dillon (2010) 6-bit APN permutation** (`dillon2010Table : BitVec 6 → BitVec 6`)
   and **exact FIDES (Bilgin et al., CHES 2013) 6-bit APN S-box** (`fides2013Table : BitVec 6 → BitVec 6`),
   certified affine-equivalent via `dillon2010_eq_fides2013_affine` (`S_Dillon2010(x) = S_FIDES2013(1 ⊕ M x)`).
-/

namespace SboxAES108

/-! ### Balanced Binary-Tree Universal Quantification over `BitVec n` (Depth `n`) -/

/-- Balanced binary tree check of `p k = true` for all `lo ≤ k < lo + 2^n`. -/
def allPow2 (lo : Nat) : Nat → (Nat → Bool) → Bool
  | 0, p     => p lo
  | n + 1, p => allPow2 lo n p && allPow2 (lo + 2 ^ n) n p

theorem allPow2_sound (lo n : Nat) (p : Nat → Bool) (h : allPow2 lo n p = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ n → p k = true := by
  induction n generalizing lo with
  | zero =>
    intro k hlo hhi
    have heq : k = lo := by omega
    subst heq
    exact h
  | succ m ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    intro k hlo hhi
    by_cases hmid : k < lo + 2 ^ m
    · exact ih lo h.1 k hlo hmid
    · have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
        rw [Nat.pow_succ]; omega
      exact ih (lo + 2 ^ m) h.2 k (by omega) (by omega)

def allBV (n : Nat) (p : BitVec n → Bool) : Bool :=
  allPow2 0 n (fun k => p (BitVec.ofNat n k))

theorem allBV_sound (n : Nat) (p : BitVec n → Bool) (h : allBV n p = true) :
    ∀ x : BitVec n, p x = true := by
  intro x
  have hk := allPow2_sound 0 n (fun k => p (BitVec.ofNat n k)) h x.toNat (Nat.zero_le _)
    (by simpa using x.isLt)
  simpa using hk

theorem all8_sound (p : Nat → Bool) (h : allPow2 0 3 p = true) :
    ∀ k, k < 8 → p k = true := by
  intro k hk
  exact allPow2_sound 0 3 p h k (Nat.zero_le _) (by omega)

/-- Linear map on `BitVec 8` specified by its 8 column images `cols[0..7]`. -/
def applyLin8 (cols : Fin 8 → BitVec 8) (x : BitVec 8) : BitVec 8 :=
  (if x.getLsbD 0 then cols 0 else 0) ^^^
  (if x.getLsbD 1 then cols 1 else 0) ^^^
  (if x.getLsbD 2 then cols 2 else 0) ^^^
  (if x.getLsbD 3 then cols 3 else 0) ^^^
  (if x.getLsbD 4 then cols 4 else 0) ^^^
  (if x.getLsbD 5 then cols 5 else 0) ^^^
  (if x.getLsbD 6 then cols 6 else 0) ^^^
  (if x.getLsbD 7 then cols 7 else 0)

theorem applyLin8_xor (cols : Fin 8 → BitVec 8) (x y : BitVec 8) :
    applyLin8 cols (x ^^^ y) = applyLin8 cols x ^^^ applyLin8 cols y := by
  have hbit : ∀ (c : BitVec 8) (b1 b2 : Bool),
      (if xor b1 b2 then c else 0) = (if b1 then c else 0) ^^^ (if b2 then c else 0) := by
    intro c b1 b2; cases b1 <;> cases b2 <;> simp
  simp only [applyLin8, BitVec.getLsbD_xor, hbit]
  ac_rfl

theorem applyLin8_zero (cols : Fin 8 → BitVec 8) :
    applyLin8 cols 0 = 0 := by
  simp [applyLin8]

/-! ### Exact Finite Field $\mathbb{F}_{2^8} = \mathbb{F}_2[x]/(p(x))$ -/

/-- Multiply by $x$ in $\mathbb{F}_2[x]/(p(x))$ where `red = p mod 256`. -/
def gf256Xtime (red : BitVec 8) (a : BitVec 8) : BitVec 8 :=
  let s := a <<< 1
  if a.getLsbD 7 then s ^^^ red else s

theorem gf256Xtime_xor (red a b : BitVec 8) :
    gf256Xtime red (a ^^^ b) = gf256Xtime red a ^^^ gf256Xtime red b := by
  simp only [gf256Xtime, BitVec.getLsbD_xor]
  have hs : (a ^^^ b) <<< 1 = (a <<< 1) ^^^ (b <<< 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    cases i with
    | zero => simp
    | succ j => simp
  rw [hs]
  cases a.getLsbD 7 <;> cases b.getLsbD 7
  · simp
  · simp; ac_rfl
  · simp; ac_rfl
  · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hrr : (a <<< 1 ^^^ red) ^^^ (b <<< 1 ^^^ red) =
        (a <<< 1 ^^^ b <<< 1) ^^^ (red ^^^ red) := by ac_rfl
    rw [hrr, BitVec.xor_self, BitVec.xor_zero]

/-- Iterated `xtime^k(a)`. -/
def gf256XtimePow (red : BitVec 8) : Nat → BitVec 8 → BitVec 8
  | 0, a => a
  | k + 1, a => gf256Xtime red (gf256XtimePow red k a)

theorem gf256XtimePow_xor (red : BitVec 8) (k : Nat) (a b : BitVec 8) :
    gf256XtimePow red k (a ^^^ b) = gf256XtimePow red k a ^^^ gf256XtimePow red k b := by
  induction k with
  | zero => rfl
  | succ j ih => simp only [gf256XtimePow, ih, gf256Xtime_xor]

theorem gf256XtimePow_zero (red : BitVec 8) (k : Nat) :
    gf256XtimePow red k 0#8 = 0#8 := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [gf256XtimePow, ih, gf256Xtime]
    rfl

/-- Exact $\mathbb{F}_{2^8}$ multiplication `a * b mod poly` (bilinear form). -/
def gf256Mul (poly : Nat) (a b : BitVec 8) : BitVec 8 :=
  let red := BitVec.ofNat 8 poly
  (if b.getLsbD 0 then gf256XtimePow red 0 a else 0) ^^^
  (if b.getLsbD 1 then gf256XtimePow red 1 a else 0) ^^^
  (if b.getLsbD 2 then gf256XtimePow red 2 a else 0) ^^^
  (if b.getLsbD 3 then gf256XtimePow red 3 a else 0) ^^^
  (if b.getLsbD 4 then gf256XtimePow red 4 a else 0) ^^^
  (if b.getLsbD 5 then gf256XtimePow red 5 a else 0) ^^^
  (if b.getLsbD 6 then gf256XtimePow red 6 a else 0) ^^^
  (if b.getLsbD 7 then gf256XtimePow red 7 a else 0)

theorem gf256Mul_xor_right (poly : Nat) (a b c : BitVec 8) :
    gf256Mul poly a (b ^^^ c) = gf256Mul poly a b ^^^ gf256Mul poly a c := by
  have hbit : ∀ (v : BitVec 8) (b1 b2 : Bool),
      (if xor b1 b2 then v else 0) = (if b1 then v else 0) ^^^ (if b2 then v else 0) := by
    intro v b1 b2; cases b1 <;> cases b2 <;> simp
  simp only [gf256Mul, BitVec.getLsbD_xor, hbit]
  ac_rfl

theorem gf256Mul_xor_left (poly : Nat) (a b c : BitVec 8) :
    gf256Mul poly (a ^^^ b) c = gf256Mul poly a c ^^^ gf256Mul poly b c := by
  have hbit : ∀ (flag : Bool) (u v : BitVec 8),
      (if flag then u ^^^ v else 0) = (if flag then u else 0) ^^^ (if flag then v else 0) := by
    intro flag u v; cases flag <;> simp
  simp only [gf256Mul, gf256XtimePow_xor, hbit]
  ac_rfl

theorem gf256Mul_zero_right (poly : Nat) (a : BitVec 8) : gf256Mul poly a 0#8 = 0#8 := by
  simp [gf256Mul]

theorem gf256Mul_zero_left (poly : Nat) (b : BitVec 8) : gf256Mul poly 0#8 b = 0#8 := by
  simp only [gf256Mul, gf256XtimePow_zero]
  simp

/-- Standard basis vector `e_i = 1 <<< i` in `BitVec 8`. -/
def basis8 (i : Nat) : BitVec 8 := BitVec.ofNat 8 (1 <<< i)

theorem bv8_basis_decomp (x : BitVec 8) :
    x = (if x.getLsbD 0 then basis8 0 else 0#8) ^^^
        (if x.getLsbD 1 then basis8 1 else 0#8) ^^^
        (if x.getLsbD 2 then basis8 2 else 0#8) ^^^
        (if x.getLsbD 3 then basis8 3 else 0#8) ^^^
        (if x.getLsbD 4 then basis8 4 else 0#8) ^^^
        (if x.getLsbD 5 then basis8 5 else 0#8) ^^^
        (if x.getLsbD 6 then basis8 6 else 0#8) ^^^
        (if x.getLsbD 7 then basis8 7 else 0#8) := by
  have h : allBV 8 (fun v =>
      v == ((if v.getLsbD 0 then basis8 0 else 0#8) ^^^
            (if v.getLsbD 1 then basis8 1 else 0#8) ^^^
            (if v.getLsbD 2 then basis8 2 else 0#8) ^^^
            (if v.getLsbD 3 then basis8 3 else 0#8) ^^^
            (if v.getLsbD 4 then basis8 4 else 0#8) ^^^
            (if v.getLsbD 5 then basis8 5 else 0#8) ^^^
            (if v.getLsbD 6 then basis8 6 else 0#8) ^^^
            (if v.getLsbD 7 then basis8 7 else 0#8))) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h x)

/-- AES $\mathbb{F}_{2^8}$ multiplication shorthand (`mod 0x11b`). -/
abbrev aesMul (a b : BitVec 8) : BitVec 8 := gf256Mul 0x11b a b

theorem aesMul_zero_left (b : BitVec 8) : aesMul 0#8 b = 0#8 := gf256Mul_zero_left 0x11b b
theorem aesMul_zero_right (a : BitVec 8) : aesMul a 0#8 = 0#8 := gf256Mul_zero_right 0x11b a

private theorem aesMul_comm_basis (i j : Nat) (hi : i < 8) (hj : j < 8) :
    aesMul (basis8 i) (basis8 j) = aesMul (basis8 j) (basis8 i) := by
  have h : allPow2 0 3 (fun ii => allPow2 0 3 (fun jj =>
      aesMul (basis8 ii) (basis8 jj) == aesMul (basis8 jj) (basis8 ii))) = true := by rfl
  exact beq_iff_eq.mp (all8_sound _ (all8_sound _ h i hi) j hj)

private theorem aesMul_assoc_basis (i j k : Nat) (hi : i < 8) (hj : j < 8) (hk : k < 8) :
    aesMul (aesMul (basis8 i) (basis8 j)) (basis8 k) =
    aesMul (basis8 i) (aesMul (basis8 j) (basis8 k)) := by
  have h : allPow2 0 3 (fun ii => allPow2 0 3 (fun jj => allPow2 0 3 (fun kk =>
      aesMul (aesMul (basis8 ii) (basis8 jj)) (basis8 kk) ==
      aesMul (basis8 ii) (aesMul (basis8 jj) (basis8 kk))))) = true := by rfl
  exact beq_iff_eq.mp (all8_sound _ (all8_sound _ (all8_sound _ h i hi) j hj) k hk)

private theorem aesMul_comm_left_basis (i : Nat) (hi : i < 8) (b : BitVec 8) :
    aesMul (basis8 i) b = aesMul b (basis8 i) := by
  have hterm : ∀ (j : Nat), j < 8 → ∀ (flag : Bool),
      aesMul (basis8 i) (if flag then basis8 j else 0#8) =
      aesMul (if flag then basis8 j else 0#8) (basis8 i) := by
    intro j hj flag
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [aesMul_zero_right, aesMul_zero_left]
    · exact aesMul_comm_basis i j hi hj
  rw [bv8_basis_decomp b]
  simp only [gf256Mul_xor_right, gf256Mul_xor_left]
  simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

/-- **Pure-kernel Commutativity of AES $\mathbb{F}_{2^8}$ Multiplication**. -/
theorem aesMul_comm (a b : BitVec 8) : aesMul a b = aesMul b a := by
  have hterm : ∀ (i : Nat), i < 8 → ∀ (flag : Bool),
      aesMul (if flag then basis8 i else 0#8) b =
      aesMul b (if flag then basis8 i else 0#8) := by
    intro i hi flag
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [aesMul_zero_left, aesMul_zero_right]
    · exact aesMul_comm_left_basis i hi b
  rw [bv8_basis_decomp a]
  simp only [gf256Mul_xor_left, gf256Mul_xor_right]
  simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

private theorem aesMul_assoc_basis2 (i j : Nat) (hi : i < 8) (hj : j < 8) (c : BitVec 8) :
    aesMul (aesMul (basis8 i) (basis8 j)) c = aesMul (basis8 i) (aesMul (basis8 j) c) := by
  have hterm : ∀ (k : Nat), k < 8 → ∀ (flag : Bool),
      aesMul (aesMul (basis8 i) (basis8 j)) (if flag then basis8 k else 0#8) =
      aesMul (basis8 i) (aesMul (basis8 j) (if flag then basis8 k else 0#8)) := by
    intro k hk flag
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [aesMul_zero_right, aesMul_zero_right, aesMul_zero_right]
    · exact aesMul_assoc_basis i j k hi hj hk
  rw [bv8_basis_decomp c]
  simp only [gf256Mul_xor_right]
  simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

private theorem aesMul_assoc_basis1 (i : Nat) (hi : i < 8) (b c : BitVec 8) :
    aesMul (aesMul (basis8 i) b) c = aesMul (basis8 i) (aesMul b c) := by
  have hterm : ∀ (j : Nat), j < 8 → ∀ (flag : Bool),
      aesMul (aesMul (basis8 i) (if flag then basis8 j else 0#8)) c =
      aesMul (basis8 i) (aesMul (if flag then basis8 j else 0#8) c) := by
    intro j hj flag
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [aesMul_zero_right, aesMul_zero_left, aesMul_zero_right]
    · exact aesMul_assoc_basis2 i j hi hj c
  rw [bv8_basis_decomp b]
  simp only [gf256Mul_xor_right, gf256Mul_xor_left]
  simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

/-- **Pure-kernel Associativity of AES $\mathbb{F}_{2^8}$ Multiplication**. -/
theorem aesMul_assoc (a b c : BitVec 8) : aesMul (aesMul a b) c = aesMul a (aesMul b c) := by
  have hterm : ∀ (i : Nat), i < 8 → ∀ (flag : Bool),
      aesMul (aesMul (if flag then basis8 i else 0#8) b) c =
      aesMul (if flag then basis8 i else 0#8) (aesMul b c) := by
    intro i hi flag
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [aesMul_zero_left, aesMul_zero_left, aesMul_zero_left]
    · exact aesMul_assoc_basis1 i hi b c
  rw [bv8_basis_decomp a]
  simp only [gf256Mul_xor_left]
  simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

theorem aesMul_one_right (a : BitVec 8) : aesMul a 1#8 = a := by
  have h : allBV 8 (fun v => aesMul v 1#8 == v) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h a)

theorem aesMul_one_left (a : BitVec 8) : aesMul 1#8 a = a := by
  rw [aesMul_comm, aesMul_one_right]

/-! ### Exact $\mathbb{F}_{2^8}$ Inversion (Certifiably Verified via `a * inv(a) = 1`) -/

def aesInvTable16 : Array (Array (BitVec 8)) := #[
  #[0x00#8, 0x01#8, 0x8d#8, 0xf6#8, 0xcb#8, 0x52#8, 0x7b#8, 0xd1#8, 0xe8#8, 0x4f#8, 0x29#8, 0xc0#8, 0xb0#8, 0xe1#8, 0xe5#8, 0xc7#8],
  #[0x74#8, 0xb4#8, 0xaa#8, 0x4b#8, 0x99#8, 0x2b#8, 0x60#8, 0x5f#8, 0x58#8, 0x3f#8, 0xfd#8, 0xcc#8, 0xff#8, 0x40#8, 0xee#8, 0xb2#8],
  #[0x3a#8, 0x6e#8, 0x5a#8, 0xf1#8, 0x55#8, 0x4d#8, 0xa8#8, 0xc9#8, 0xc1#8, 0x0a#8, 0x98#8, 0x15#8, 0x30#8, 0x44#8, 0xa2#8, 0xc2#8],
  #[0x2c#8, 0x45#8, 0x92#8, 0x6c#8, 0xf3#8, 0x39#8, 0x66#8, 0x42#8, 0xf2#8, 0x35#8, 0x20#8, 0x6f#8, 0x77#8, 0xbb#8, 0x59#8, 0x19#8],
  #[0x1d#8, 0xfe#8, 0x37#8, 0x67#8, 0x2d#8, 0x31#8, 0xf5#8, 0x69#8, 0xa7#8, 0x64#8, 0xab#8, 0x13#8, 0x54#8, 0x25#8, 0xe9#8, 0x09#8],
  #[0xed#8, 0x5c#8, 0x05#8, 0xca#8, 0x4c#8, 0x24#8, 0x87#8, 0xbf#8, 0x18#8, 0x3e#8, 0x22#8, 0xf0#8, 0x51#8, 0xec#8, 0x61#8, 0x17#8],
  #[0x16#8, 0x5e#8, 0xaf#8, 0xd3#8, 0x49#8, 0xa6#8, 0x36#8, 0x43#8, 0xf4#8, 0x47#8, 0x91#8, 0xdf#8, 0x33#8, 0x93#8, 0x21#8, 0x3b#8],
  #[0x79#8, 0xb7#8, 0x97#8, 0x85#8, 0x10#8, 0xb5#8, 0xba#8, 0x3c#8, 0xb6#8, 0x70#8, 0xd0#8, 0x06#8, 0xa1#8, 0xfa#8, 0x81#8, 0x82#8],
  #[0x83#8, 0x7e#8, 0x7f#8, 0x80#8, 0x96#8, 0x73#8, 0xbe#8, 0x56#8, 0x9b#8, 0x9e#8, 0x95#8, 0xd9#8, 0xf7#8, 0x02#8, 0xb9#8, 0xa4#8],
  #[0xde#8, 0x6a#8, 0x32#8, 0x6d#8, 0xd8#8, 0x8a#8, 0x84#8, 0x72#8, 0x2a#8, 0x14#8, 0x9f#8, 0x88#8, 0xf9#8, 0xdc#8, 0x89#8, 0x9a#8],
  #[0xfb#8, 0x7c#8, 0x2e#8, 0xc3#8, 0x8f#8, 0xb8#8, 0x65#8, 0x48#8, 0x26#8, 0xc8#8, 0x12#8, 0x4a#8, 0xce#8, 0xe7#8, 0xd2#8, 0x62#8],
  #[0x0c#8, 0xe0#8, 0x1f#8, 0xef#8, 0x11#8, 0x75#8, 0x78#8, 0x71#8, 0xa5#8, 0x8e#8, 0x76#8, 0x3d#8, 0xbd#8, 0xbc#8, 0x86#8, 0x57#8],
  #[0x0b#8, 0x28#8, 0x2f#8, 0xa3#8, 0xda#8, 0xd4#8, 0xe4#8, 0x0f#8, 0xa9#8, 0x27#8, 0x53#8, 0x04#8, 0x1b#8, 0xfc#8, 0xac#8, 0xe6#8],
  #[0x7a#8, 0x07#8, 0xae#8, 0x63#8, 0xc5#8, 0xdb#8, 0xe2#8, 0xea#8, 0x94#8, 0x8b#8, 0xc4#8, 0xd5#8, 0x9d#8, 0xf8#8, 0x90#8, 0x6b#8],
  #[0xb1#8, 0x0d#8, 0xd6#8, 0xeb#8, 0xc6#8, 0x0e#8, 0xcf#8, 0xad#8, 0x08#8, 0x4e#8, 0xd7#8, 0xe3#8, 0x5d#8, 0x50#8, 0x1e#8, 0xb3#8],
  #[0x5b#8, 0x23#8, 0x38#8, 0x34#8, 0x68#8, 0x46#8, 0x03#8, 0x8c#8, 0xdd#8, 0x9c#8, 0x7d#8, 0xa0#8, 0xcd#8, 0x1a#8, 0x41#8, 0x1c#8]
]

/-- Exact multiplicative inverse in $\mathbb{F}_2[x]/(x^8+x^4+x^3+x+1)$ (with $0 \mapsto 0$).
    Certified algebraically by `aesInv_zero`, `aesMul_aesInv`, and `aesInv_unique`. -/
def aesInv (a : BitVec 8) : BitVec 8 :=
  (aesInvTable16.getD (a.toNat >>> 4) #[]).getD (a.toNat &&& 0xf) 0#8

theorem aesInv_zero : aesInv 0#8 = 0#8 := rfl

/-- **Algebraic Field-Inverse Certification**: for EVERY nonzero $a \in \mathbb{F}_{2^8}$,
    $a \cdot \mathrm{aesInv}(a) = 1 \pmod{x^8+x^4+x^3+x+1}$. -/
theorem aesMul_aesInv (a : BitVec 8) (ha : a ≠ 0#8) : aesMul a (aesInv a) = 1#8 := by
  have h : allBV 8 (fun v => (v == 0#8) || (aesMul v (aesInv v) == 1#8)) = true := by rfl
  have hv := allBV_sound 8 _ h a
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  cases hv with
  | inl h0 => exact absurd h0 ha
  | inr h1 => exact h1

/-- **Uniqueness of $\mathbb{F}_{2^8}$ Inversion**: any function satisfying
    $f(0)=0$ and $a \cdot f(a) = 1$ for $a \neq 0$ equals `aesInv` identically. -/
theorem aesInv_unique (f : BitVec 8 → BitVec 8)
    (h0 : f 0#8 = 0#8) (h1 : ∀ a ≠ 0#8, aesMul a (f a) = 1#8) :
    ∀ a : BitVec 8, f a = aesInv a := by
  intro a
  by_cases ha : a = 0#8
  · subst ha; exact h0
  · calc f a
        = aesMul 1#8 (f a) := (aesMul_one_left _).symm
      _ = aesMul (aesMul (aesInv a) a) (f a) := by
          rw [aesMul_comm (aesInv a) a, aesMul_aesInv a ha]
      _ = aesMul (aesInv a) (aesMul a (f a)) := aesMul_assoc _ _ _
      _ = aesMul (aesInv a) 1#8 := by rw [h1 a ha]
      _ = aesInv a := aesMul_one_right _

theorem aesInv_aesInv (a : BitVec 8) : aesInv (aesInv a) = a := by
  have h : allBV 8 (fun v => aesInv (aesInv v) == v) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h a)

theorem aesMul_eq_zero_iff (a b : BitVec 8) : aesMul a b = 0#8 ↔ a = 0#8 ∨ b = 0#8 := by
  constructor
  · intro hab
    by_cases ha : a = 0#8
    · exact Or.inl ha
    · right
      have h1 := congrArg (aesMul (aesInv a)) hab
      rw [← aesMul_assoc, aesMul_comm (aesInv a) a, aesMul_aesInv a ha, aesMul_one_left,
        aesMul_zero_right] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact aesMul_zero_left b
    · exact aesMul_zero_right a

/-- Multiplicativity of `aesInv` (`(a * b)^{-1} = a^{-1} * b^{-1}` on all of $\mathbb{F}_{2^8}$). -/
theorem aesInv_mul (a b : BitVec 8) : aesInv (aesMul a b) = aesMul (aesInv a) (aesInv b) := by
  by_cases ha : a = 0#8
  · subst ha; rw [aesMul_zero_left, aesInv_zero, aesMul_zero_left]
  · by_cases hb : b = 0#8
    · subst hb; rw [aesMul_zero_right, aesInv_zero, aesMul_zero_right]
    · have hab : aesMul a b ≠ 0#8 := by
        intro h0
        rcases (aesMul_eq_zero_iff a b).mp h0 with h | h
        · exact ha h
        · exact hb h
      have h1 : aesMul (aesMul a b) (aesMul (aesInv a) (aesInv b)) = 1#8 := by
        calc aesMul (aesMul a b) (aesMul (aesInv a) (aesInv b))
            = aesMul (aesMul a (aesInv a)) (aesMul b (aesInv b)) := by
              rw [aesMul_assoc, ← aesMul_assoc b (aesInv a) (aesInv b),
                aesMul_comm b (aesInv a), aesMul_assoc (aesInv a) b (aesInv b),
                ← aesMul_assoc a (aesInv a)]
          _ = aesMul 1#8 1#8 := by rw [aesMul_aesInv a ha, aesMul_aesInv b hb]
          _ = 1#8 := aesMul_one_right 1#8
      calc aesInv (aesMul a b)
          = aesMul (aesInv (aesMul a b)) 1#8 := (aesMul_one_right _).symm
        _ = aesMul (aesInv (aesMul a b)) (aesMul (aesMul a b) (aesMul (aesInv a) (aesInv b))) := by
            rw [h1]
        _ = aesMul (aesMul (aesInv (aesMul a b)) (aesMul a b)) (aesMul (aesInv a) (aesInv b)) := by
            rw [← aesMul_assoc]
        _ = aesMul 1#8 (aesMul (aesInv a) (aesInv b)) := by
            rw [aesMul_comm (aesInv (aesMul a b)), aesMul_aesInv _ hab]
        _ = aesMul (aesInv a) (aesInv b) := aesMul_one_left _

/-! ### Standard 1: FIPS 197 AES S-Box -/

/-- FIPS 197 AES linear part of the affine map:
    circulant rotation `y ⊕ rotl1(y) ⊕ rotl2(y) ⊕ rotl3(y) ⊕ rotl4(y)`. -/
def aesLin (y : BitVec 8) : BitVec 8 :=
  y ^^^ y.rotateLeft 1 ^^^ y.rotateLeft 2 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 4

/-- Inverse of `aesLin`. -/
def aesLinInv (y : BitVec 8) : BitVec 8 :=
  y.rotateLeft 1 ^^^ y.rotateLeft 3 ^^^ y.rotateLeft 6

/-- **FIPS 197 AES S-box** defined directly from $\mathbb{F}_{2^8}$ inversion (`0x11b`) + affine map. -/
def aesSbox (x : BitVec 8) : BitVec 8 :=
  aesLin (aesInv x) ^^^ 0x63#8

private theorem rotateLeft_xor_bv8 (x y : BitVec 8) (k : Nat) :
    (x ^^^ y).rotateLeft k = x.rotateLeft k ^^^ y.rotateLeft k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  by_cases hlt : i < k % 8 <;> simp [hi, hlt]

theorem aesLin_xor (x y : BitVec 8) : aesLin (x ^^^ y) = aesLin x ^^^ aesLin y := by
  simp only [aesLin, rotateLeft_xor_bv8]
  ac_rfl

theorem aesLin_inv_left (x : BitVec 8) : aesLinInv (aesLin x) = x := by
  have h : allBV 8 (fun v => aesLinInv (aesLin v) == v) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h x)

theorem aesLin_inv_right (x : BitVec 8) : aesLin (aesLinInv x) = x := by
  have h : allBV 8 (fun v => aesLin (aesLinInv v) == v) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h x)

/-- Official FIPS 197 16×16 AES S-box lookup table (FIPS 197 Table 7). -/
def fips197AesTable16 : Array (Array (BitVec 8)) := #[
  #[0x63#8, 0x7c#8, 0x77#8, 0x7b#8, 0xf2#8, 0x6b#8, 0x6f#8, 0xc5#8, 0x30#8, 0x01#8, 0x67#8, 0x2b#8, 0xfe#8, 0xd7#8, 0xab#8, 0x76#8],
  #[0xca#8, 0x82#8, 0xc9#8, 0x7d#8, 0xfa#8, 0x59#8, 0x47#8, 0xf0#8, 0xad#8, 0xd4#8, 0xa2#8, 0xaf#8, 0x9c#8, 0xa4#8, 0x72#8, 0xc0#8],
  #[0xb7#8, 0xfd#8, 0x93#8, 0x26#8, 0x36#8, 0x3f#8, 0xf7#8, 0xcc#8, 0x34#8, 0xa5#8, 0xe5#8, 0xf1#8, 0x71#8, 0xd8#8, 0x31#8, 0x15#8],
  #[0x04#8, 0xc7#8, 0x23#8, 0xc3#8, 0x18#8, 0x96#8, 0x05#8, 0x9a#8, 0x07#8, 0x12#8, 0x80#8, 0xe2#8, 0xeb#8, 0x27#8, 0xb2#8, 0x75#8],
  #[0x09#8, 0x83#8, 0x2c#8, 0x1a#8, 0x1b#8, 0x6e#8, 0x5a#8, 0xa0#8, 0x52#8, 0x3b#8, 0xd6#8, 0xb3#8, 0x29#8, 0xe3#8, 0x2f#8, 0x84#8],
  #[0x53#8, 0xd1#8, 0x00#8, 0xed#8, 0x20#8, 0xfc#8, 0xb1#8, 0x5b#8, 0x6a#8, 0xcb#8, 0xbe#8, 0x39#8, 0x4a#8, 0x4c#8, 0x58#8, 0xcf#8],
  #[0xd0#8, 0xef#8, 0xaa#8, 0xfb#8, 0x43#8, 0x4d#8, 0x33#8, 0x85#8, 0x45#8, 0xf9#8, 0x02#8, 0x7f#8, 0x50#8, 0x3c#8, 0x9f#8, 0xa8#8],
  #[0x51#8, 0xa3#8, 0x40#8, 0x8f#8, 0x92#8, 0x9d#8, 0x38#8, 0xf5#8, 0xbc#8, 0xb6#8, 0xda#8, 0x21#8, 0x10#8, 0xff#8, 0xf3#8, 0xd2#8],
  #[0xcd#8, 0x0c#8, 0x13#8, 0xec#8, 0x5f#8, 0x97#8, 0x44#8, 0x17#8, 0xc4#8, 0xa7#8, 0x7e#8, 0x3d#8, 0x64#8, 0x5d#8, 0x19#8, 0x73#8],
  #[0x60#8, 0x81#8, 0x4f#8, 0xdc#8, 0x22#8, 0x2a#8, 0x90#8, 0x88#8, 0x46#8, 0xee#8, 0xb8#8, 0x14#8, 0xde#8, 0x5e#8, 0x0b#8, 0xdb#8],
  #[0xe0#8, 0x32#8, 0x3a#8, 0x0a#8, 0x49#8, 0x06#8, 0x24#8, 0x5c#8, 0xc2#8, 0xd3#8, 0xac#8, 0x62#8, 0x91#8, 0x95#8, 0xe4#8, 0x79#8],
  #[0xe7#8, 0xc8#8, 0x37#8, 0x6d#8, 0x8d#8, 0xd5#8, 0x4e#8, 0xa9#8, 0x6c#8, 0x56#8, 0xf4#8, 0xea#8, 0x65#8, 0x7a#8, 0xae#8, 0x08#8],
  #[0xba#8, 0x78#8, 0x25#8, 0x2e#8, 0x1c#8, 0xa6#8, 0xb4#8, 0xc6#8, 0xe8#8, 0xdd#8, 0x74#8, 0x1f#8, 0x4b#8, 0xbd#8, 0x8b#8, 0x8a#8],
  #[0x70#8, 0x3e#8, 0xb5#8, 0x66#8, 0x48#8, 0x03#8, 0xf6#8, 0x0e#8, 0x61#8, 0x35#8, 0x57#8, 0xb9#8, 0x86#8, 0xc1#8, 0x1d#8, 0x9e#8],
  #[0xe1#8, 0xf8#8, 0x98#8, 0x11#8, 0x69#8, 0xd9#8, 0x8e#8, 0x94#8, 0x9b#8, 0x1e#8, 0x87#8, 0xe9#8, 0xce#8, 0x55#8, 0x28#8, 0xdf#8],
  #[0x8c#8, 0xa1#8, 0x89#8, 0x0d#8, 0xbf#8, 0xe6#8, 0x42#8, 0x68#8, 0x41#8, 0x99#8, 0x2d#8, 0x0f#8, 0xb0#8, 0x54#8, 0xbb#8, 0x16#8]
]

def fips197AesLookup (x : BitVec 8) : BitVec 8 :=
  (fips197AesTable16.getD (x.toNat >>> 4) #[]).getD (x.toNat &&& 0xf) 0#8

theorem aesSbox_eq_fips197Table (x : BitVec 8) :
    aesSbox x = fips197AesLookup x := by
  have h : allBV 8 (fun v => aesSbox v == fips197AesLookup v) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h x)

/-! ### Standard 2: GB/T 32907-2016 SM4 S-Box -/

def sm4InvTable16 : Array (Array (BitVec 8)) := #[
  #[0x00#8, 0x01#8, 0xfa#8, 0xac#8, 0x7d#8, 0x64#8, 0x56#8, 0x95#8, 0xc4#8, 0x73#8, 0x32#8, 0xe0#8, 0x2b#8, 0x76#8, 0xb0#8, 0x8f#8],
  #[0x62#8, 0xd6#8, 0xc3#8, 0xf4#8, 0x19#8, 0xee#8, 0x70#8, 0x81#8, 0xef#8, 0x14#8, 0x3b#8, 0x82#8, 0x58#8, 0xf3#8, 0xbd#8, 0x61#8],
  #[0x31#8, 0x8c#8, 0x6b#8, 0x84#8, 0x9b#8, 0xa9#8, 0x7a#8, 0x51#8, 0xf6#8, 0xf0#8, 0x77#8, 0x0c#8, 0x38#8, 0x7e#8, 0xba#8, 0x75#8],
  #[0x8d#8, 0x20#8, 0x0a#8, 0xe1#8, 0xe7#8, 0xff#8, 0x41#8, 0xe3#8, 0x2c#8, 0x7f#8, 0x83#8, 0x1a#8, 0xa4#8, 0x4c#8, 0xca#8, 0x5a#8],
  #[0xe2#8, 0x36#8, 0x46#8, 0x96#8, 0xcf#8, 0xcc#8, 0x42#8, 0x97#8, 0xb7#8, 0x9e#8, 0xae#8, 0x86#8, 0x3d#8, 0xa5#8, 0xd2#8, 0x92#8],
  #[0x7b#8, 0x27#8, 0x78#8, 0xb3#8, 0xc1#8, 0x5f#8, 0x06#8, 0x94#8, 0x1c#8, 0xf2#8, 0x3f#8, 0xcb#8, 0x5d#8, 0x5c#8, 0xc0#8, 0x55#8],
  #[0xbc#8, 0x1f#8, 0x10#8, 0xd7#8, 0x05#8, 0x7c#8, 0x8a#8, 0x6f#8, 0x89#8, 0x9c#8, 0x85#8, 0x22#8, 0xda#8, 0xd8#8, 0x8b#8, 0x67#8],
  #[0x16#8, 0x80#8, 0xc5#8, 0x09#8, 0xbb#8, 0x2f#8, 0x0d#8, 0x2a#8, 0x52#8, 0xb2#8, 0x26#8, 0x50#8, 0x65#8, 0x04#8, 0x2d#8, 0x39#8],
  #[0x71#8, 0x17#8, 0x1b#8, 0x3a#8, 0x23#8, 0x6a#8, 0x4b#8, 0xaf#8, 0x9d#8, 0x68#8, 0x66#8, 0x6e#8, 0x21#8, 0x30#8, 0xb1#8, 0x0f#8],
  #[0xa1#8, 0xc6#8, 0x4f#8, 0xd3#8, 0x57#8, 0x07#8, 0x43#8, 0x47#8, 0xe4#8, 0xb5#8, 0xa8#8, 0x24#8, 0x69#8, 0x88#8, 0x49#8, 0xb6#8],
  #[0xc7#8, 0x90#8, 0xe9#8, 0xa6#8, 0x3c#8, 0x4d#8, 0xa3#8, 0xe8#8, 0x9a#8, 0x25#8, 0xd5#8, 0xb9#8, 0x03#8, 0xfb#8, 0x4a#8, 0x87#8],
  #[0x0e#8, 0x8e#8, 0x79#8, 0x53#8, 0xe5#8, 0x99#8, 0x9f#8, 0x48#8, 0xd4#8, 0xab#8, 0x2e#8, 0x74#8, 0x60#8, 0x1e#8, 0xd0#8, 0xdc#8],
  #[0x5e#8, 0x54#8, 0xf5#8, 0x12#8, 0x08#8, 0x72#8, 0x91#8, 0xa0#8, 0xf8#8, 0xde#8, 0x3e#8, 0x5b#8, 0x45#8, 0xce#8, 0xcd#8, 0x44#8],
  #[0xbe#8, 0xdd#8, 0x4e#8, 0x93#8, 0xb8#8, 0xaa#8, 0x11#8, 0x63#8, 0x6d#8, 0xdb#8, 0x6c#8, 0xd9#8, 0xbf#8, 0xd1#8, 0xc9#8, 0xf9#8],
  #[0x0b#8, 0x33#8, 0x40#8, 0x37#8, 0x98#8, 0xb4#8, 0xfe#8, 0x34#8, 0xa7#8, 0xa2#8, 0xed#8, 0xfd#8, 0xfc#8, 0xea#8, 0x15#8, 0x18#8],
  #[0x29#8, 0xf7#8, 0x59#8, 0x1d#8, 0x13#8, 0xc2#8, 0x28#8, 0xf1#8, 0xc8#8, 0xdf#8, 0x02#8, 0xad#8, 0xec#8, 0xeb#8, 0xe6#8, 0x35#8]
]

/-- Exact multiplicative inverse in $\mathbb{F}_2[x]/(0\mathrm{x1f5})$ (with $0 \mapsto 0$). -/
def sm4Inv (a : BitVec 8) : BitVec 8 :=
  (sm4InvTable16.getD (a.toNat >>> 4) #[]).getD (a.toNat &&& 0xf) 0#8

theorem sm4Inv_zero : sm4Inv 0#8 = 0#8 := rfl

theorem sm4Mul_sm4Inv (a : BitVec 8) (ha : a ≠ 0#8) : gf256Mul 0x1f5 a (sm4Inv a) = 1#8 := by
  have h : allBV 8 (fun v => (v == 0#8) || (gf256Mul 0x1f5 v (sm4Inv v) == 1#8)) = true := by rfl
  have hv := allBV_sound 8 _ h a
  simp only [Bool.or_eq_true, beq_iff_eq] at hv
  cases hv with
  | inl h0 => exact absurd h0 ha
  | inr h1 => exact h1

/-- SM4 linear matrix `L_SM4(x)` (GB/T 32907-2016 circulant rotation). -/
def sm4Lin (x : BitVec 8) : BitVec 8 :=
  x ^^^ x.rotateLeft 1 ^^^ x.rotateLeft 3 ^^^ x.rotateLeft 6 ^^^ x.rotateLeft 7

def sm4Affine (x : BitVec 8) : BitVec 8 := sm4Lin x ^^^ 0xd3#8

/-- **GB/T 32907-2016 SM4 S-box** defined directly from $\mathbb{F}_{2^8}$ inversion mod `0x1f5`. -/
def sm4Sbox (x : BitVec 8) : BitVec 8 :=
  sm4Affine (sm4Inv (sm4Affine x))

def sm4ToAesInCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x8c#8 | ⟨1, _⟩ => 0x30#8 | ⟨2, _⟩ => 0x85#8 | ⟨3, _⟩ => 0x9f#8
  | ⟨4, _⟩ => 0xdc#8 | ⟨5, _⟩ => 0x2e#8 | ⟨6, _⟩ => 0xc5#8 | ⟨7, _⟩ => 0x08#8

def sm4ToAesInInvCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x85#8 | ⟨1, _⟩ => 0xd9#8 | ⟨2, _⟩ => 0x2e#8 | ⟨3, _⟩ => 0x80#8
  | ⟨4, _⟩ => 0x55#8 | ⟨5, _⟩ => 0x57#8 | ⟨6, _⟩ => 0x44#8 | ⟨7, _⟩ => 0xaf#8

def sm4ToAesOutCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0xcb#8 | ⟨1, _⟩ => 0x23#8 | ⟨2, _⟩ => 0x74#8 | ⟨3, _⟩ => 0x8a#8
  | ⟨4, _⟩ => 0x55#8 | ⟨5, _⟩ => 0x7f#8 | ⟨6, _⟩ => 0x11#8 | ⟨7, _⟩ => 0xeb#8

def sm4ToAesOutInvCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x95#8 | ⟨1, _⟩ => 0x16#8 | ⟨2, _⟩ => 0xcc#8 | ⟨3, _⟩ => 0xa7#8
  | ⟨4, _⟩ => 0xd5#8 | ⟨5, _⟩ => 0x81#8 | ⟨6, _⟩ => 0x9c#8 | ⟨7, _⟩ => 0xb9#8

/-- Official GB/T 32907-2016 16×16 SM4 S-box lookup table. -/
def gbt32907Sm4Table16 : Array (Array (BitVec 8)) := #[
  #[0xd6#8, 0x90#8, 0xe9#8, 0xfe#8, 0xcc#8, 0xe1#8, 0x3d#8, 0xb7#8, 0x16#8, 0xb6#8, 0x14#8, 0xc2#8, 0x28#8, 0xfb#8, 0x2c#8, 0x05#8],
  #[0x2b#8, 0x67#8, 0x9a#8, 0x76#8, 0x2a#8, 0xbe#8, 0x04#8, 0xc3#8, 0xaa#8, 0x44#8, 0x13#8, 0x26#8, 0x49#8, 0x86#8, 0x06#8, 0x99#8],
  #[0x9c#8, 0x42#8, 0x50#8, 0xf4#8, 0x91#8, 0xef#8, 0x98#8, 0x7a#8, 0x33#8, 0x54#8, 0x0b#8, 0x43#8, 0xed#8, 0xcf#8, 0xac#8, 0x62#8],
  #[0xe4#8, 0xb3#8, 0x1c#8, 0xa9#8, 0xc9#8, 0x08#8, 0xe8#8, 0x95#8, 0x80#8, 0xdf#8, 0x94#8, 0xfa#8, 0x75#8, 0x8f#8, 0x3f#8, 0xa6#8],
  #[0x47#8, 0x07#8, 0xa7#8, 0xfc#8, 0xf3#8, 0x73#8, 0x17#8, 0xba#8, 0x83#8, 0x59#8, 0x3c#8, 0x19#8, 0xe6#8, 0x85#8, 0x4f#8, 0xa8#8],
  #[0x68#8, 0x6b#8, 0x81#8, 0xb2#8, 0x71#8, 0x64#8, 0xda#8, 0x8b#8, 0xf8#8, 0xeb#8, 0x0f#8, 0x4b#8, 0x70#8, 0x56#8, 0x9d#8, 0x35#8],
  #[0x1e#8, 0x24#8, 0x0e#8, 0x5e#8, 0x63#8, 0x58#8, 0xd1#8, 0xa2#8, 0x25#8, 0x22#8, 0x7c#8, 0x3b#8, 0x01#8, 0x21#8, 0x78#8, 0x87#8],
  #[0xd4#8, 0x00#8, 0x46#8, 0x57#8, 0x9f#8, 0xd3#8, 0x27#8, 0x52#8, 0x4c#8, 0x36#8, 0x02#8, 0xe7#8, 0xa0#8, 0xc4#8, 0xc8#8, 0x9e#8],
  #[0xea#8, 0xbf#8, 0x8a#8, 0xd2#8, 0x40#8, 0xc7#8, 0x38#8, 0xb5#8, 0xa3#8, 0xf7#8, 0xf2#8, 0xce#8, 0xf9#8, 0x61#8, 0x15#8, 0xa1#8],
  #[0xe0#8, 0xae#8, 0x5d#8, 0xa4#8, 0x9b#8, 0x34#8, 0x1a#8, 0x55#8, 0xad#8, 0x93#8, 0x32#8, 0x30#8, 0xf5#8, 0x8c#8, 0xb1#8, 0xe3#8],
  #[0x1d#8, 0xf6#8, 0xe2#8, 0x2e#8, 0x82#8, 0x66#8, 0xca#8, 0x60#8, 0xc0#8, 0x29#8, 0x23#8, 0xab#8, 0x0d#8, 0x53#8, 0x4e#8, 0x6f#8],
  #[0xd5#8, 0xdb#8, 0x37#8, 0x45#8, 0xde#8, 0xfd#8, 0x8e#8, 0x2f#8, 0x03#8, 0xff#8, 0x6a#8, 0x72#8, 0x6d#8, 0x6c#8, 0x5b#8, 0x51#8],
  #[0x8d#8, 0x1b#8, 0xaf#8, 0x92#8, 0xbb#8, 0xdd#8, 0xbc#8, 0x7f#8, 0x11#8, 0xd9#8, 0x5c#8, 0x41#8, 0x1f#8, 0x10#8, 0x5a#8, 0xd8#8],
  #[0x0a#8, 0xc1#8, 0x31#8, 0x88#8, 0xa5#8, 0xcd#8, 0x7b#8, 0xbd#8, 0x2d#8, 0x74#8, 0xd0#8, 0x12#8, 0xb8#8, 0xe5#8, 0xb4#8, 0xb0#8],
  #[0x89#8, 0x69#8, 0x97#8, 0x4a#8, 0x0c#8, 0x96#8, 0x77#8, 0x7e#8, 0x65#8, 0xb9#8, 0xf1#8, 0x09#8, 0xc5#8, 0x6e#8, 0xc6#8, 0x84#8],
  #[0x18#8, 0xf0#8, 0x7d#8, 0xec#8, 0x3a#8, 0xdc#8, 0x4d#8, 0x20#8, 0x79#8, 0xee#8, 0x5f#8, 0x3e#8, 0xd7#8, 0xcb#8, 0x39#8, 0x48#8]
]

def gbt32907Sm4Lookup (x : BitVec 8) : BitVec 8 :=
  (gbt32907Sm4Table16.getD (x.toNat >>> 4) #[]).getD (x.toNat &&& 0xf) 0#8

theorem sm4Sbox_eq_gbt32907Table (x : BitVec 8) :
    sm4Sbox x = gbt32907Sm4Lookup x := by
  have h : allBV 8 (fun v => sm4Sbox v == gbt32907Sm4Lookup v) = true := by rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h x)

theorem sm4Sbox_affine_equiv_aesInv (x : BitVec 8) :
    sm4Sbox x =
      applyLin8 sm4ToAesOutCols
        (aesInv (applyLin8 sm4ToAesInCols x ^^^ 0x3e#8)) ^^^ 0xd3#8 := by
  have h : allBV 8 (fun v =>
      sm4Sbox v ==
        (applyLin8 sm4ToAesOutCols
          (aesInv (applyLin8 sm4ToAesInCols v ^^^ 0x3e#8)) ^^^ 0xd3#8)) = true := by
    rfl
  exact beq_iff_eq.mp (allBV_sound 8 _ h x)

/-! ### Standard 3: Exact Dillon (2010) & Exact FIDES (CHES 2013) 6-Bit APN Permutations -/

/-- Exact Dillon (Browning et al., 2010) 6-bit APN permutation table (`0 ↦ 0`). -/
def dillon2010Array : Array (BitVec 6) := #[
   0#6, 54#6, 48#6, 13#6, 15#6, 18#6, 53#6, 35#6,
  25#6, 63#6, 45#6, 52#6,  3#6, 20#6, 41#6, 33#6,
  59#6, 36#6,  2#6, 34#6, 10#6,  8#6, 57#6, 37#6,
  60#6, 19#6, 42#6, 14#6, 50#6, 26#6, 58#6, 24#6,
  39#6, 27#6, 21#6, 17#6, 16#6, 29#6,  1#6, 62#6,
  47#6, 40#6, 51#6, 56#6,  7#6, 43#6, 44#6, 38#6,
  31#6, 11#6,  4#6, 28#6, 61#6, 46#6,  5#6, 49#6,
   9#6,  6#6, 23#6, 32#6, 30#6, 12#6, 55#6, 22#6
]

/-- **Exact Dillon (2010) 6-bit APN permutation** (`δ = 2, NL = 24, deg = 4`). -/
def dillon2010Table (x : BitVec 6) : BitVec 6 :=
  dillon2010Array.getD x.toNat 0#6

/-- Exact FIDES (Bilgin et al., CHES 2013) 6-bit APN S-box table (`0 ↦ 54`). -/
def fides2013Array : Array (BitVec 6) := #[
  54#6,  0#6, 48#6, 13#6, 15#6, 18#6, 35#6, 53#6,
  63#6, 25#6, 45#6, 52#6,  3#6, 20#6, 33#6, 41#6,
   8#6, 10#6, 57#6, 37#6, 59#6, 36#6, 34#6,  2#6,
  26#6, 50#6, 58#6, 24#6, 60#6, 19#6, 14#6, 42#6,
  46#6, 61#6,  5#6, 49#6, 31#6, 11#6, 28#6,  4#6,
  12#6, 30#6, 55#6, 22#6,  9#6,  6#6, 32#6, 23#6,
  27#6, 39#6, 21#6, 17#6, 16#6, 29#6, 62#6,  1#6,
  40#6, 47#6, 51#6, 56#6,  7#6, 43#6, 38#6, 44#6
]

/-- **Exact FIDES (Bilgin et al., CHES 2013) 6-bit APN S-box** (`δ = 2, NL = 24, deg = 4`). -/
def fides2013Table (x : BitVec 6) : BitVec 6 :=
  fides2013Array.getD x.toNat 0#6

/-- Linear map `M` on `BitVec 6` with LSB-first columns `(1, 3, 5, 8, 21, 48)`. -/
def fidesLinM (x : BitVec 6) : BitVec 6 :=
  (if x.getLsbD 0 then  1#6 else 0#6) ^^^
  (if x.getLsbD 1 then  3#6 else 0#6) ^^^
  (if x.getLsbD 2 then  5#6 else 0#6) ^^^
  (if x.getLsbD 3 then  8#6 else 0#6) ^^^
  (if x.getLsbD 4 then 21#6 else 0#6) ^^^
  (if x.getLsbD 5 then 48#6 else 0#6)

/-- Inverse linear map `M⁻¹` on `BitVec 6` with LSB-first columns `(1, 3, 5, 8, 20, 52)`. -/
def fidesLinMInv (y : BitVec 6) : BitVec 6 :=
  (if y.getLsbD 0 then  1#6 else 0#6) ^^^
  (if y.getLsbD 1 then  3#6 else 0#6) ^^^
  (if y.getLsbD 2 then  5#6 else 0#6) ^^^
  (if y.getLsbD 3 then  8#6 else 0#6) ^^^
  (if y.getLsbD 4 then 20#6 else 0#6) ^^^
  (if y.getLsbD 5 then 52#6 else 0#6)

/-- Exact input affine map `A(x) = 1 ⊕ M x` relating Dillon (2010) to FIDES (CHES 2013). -/
def fidesAffineA (x : BitVec 6) : BitVec 6 :=
  1#6 ^^^ fidesLinM x

/-- Exact inverse input affine map `A⁻¹(y) = M⁻¹ (y ⊕ 1)`. -/
def fidesAffineAInv (y : BitVec 6) : BitVec 6 :=
  fidesLinMInv (y ^^^ 1#6)

theorem fidesAffineA_left_inv (x : BitVec 6) : fidesAffineAInv (fidesAffineA x) = x := by
  have h : allBV 6 (fun v => fidesAffineAInv (fidesAffineA v) == v) = true := rfl
  exact beq_iff_eq.mp (allBV_sound 6 _ h x)

theorem fidesAffineA_right_inv (y : BitVec 6) : fidesAffineA (fidesAffineAInv y) = y := by
  have h : allBV 6 (fun v => fidesAffineA (fidesAffineAInv v) == v) = true := rfl
  exact beq_iff_eq.mp (allBV_sound 6 _ h y)

/-- **Pure-Kernel Dillon (2010) ↔ FIDES (CHES 2013) Affine Equivalence Theorem**:
    `S_Dillon2010(x) = S_FIDES2013(1 ⊕ M x)` for all 64 inputs `x : BitVec 6`. -/
theorem dillon2010_eq_fides2013_affine :
    ∀ x : BitVec 6, dillon2010Table x = fides2013Table (fidesAffineA x) := by
  have h : allBV 6 (fun v => dillon2010Table v == fides2013Table (fidesAffineA v)) = true := rfl
  intro x
  exact beq_iff_eq.mp (allBV_sound 6 _ h x)

theorem fides2013_eq_dillon2010_affine :
    ∀ y : BitVec 6, fides2013Table y = dillon2010Table (fidesAffineAInv y) := by
  intro y
  have h := dillon2010_eq_fides2013_affine (fidesAffineAInv y)
  rw [fidesAffineA_right_inv] at h
  exact h.symm

/-! ### Pre-evaluated Bit-Slices for Standard S-Boxes -/

def aesSboxSlices : List (BitVec 256) := Circuit.funcToSlices 8 aesSbox
def sm4SboxSlices : List (BitVec 256) := Circuit.funcToSlices 8 sm4Sbox
def dillon2010Slices : List (BitVec 64) := Circuit.funcToSlices 6 dillon2010Table
def fides2013Slices : List (BitVec 64) := Circuit.funcToSlices 6 fides2013Table

end SboxAES108
