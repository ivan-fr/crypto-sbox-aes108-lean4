import SboxAES108.SwarVerify

/-!
# Sound Mathematical Cryptographic Properties in Pure-Kernel Lean 4.37.0

Defines textbook cryptographic predicates (`Bijective`, `Involutory`, `DiffUniform`,
`Nonlinearity`, `AlgDegree`) and proves:
1. Full soundness bridges for SWAR 10-bit packed DDT, Kronecker-product Walsh-Hadamard
   transform, and bit-sliced Möbius ANF transform (100% pure kernel, zero `native_decide`).
2. Affine-equivalence invariance (`Bijective`, `DiffUniform`, `Nonlinearity`).
3. Multiplication symmetry of `aesInv` (`δ = 4, NL = 112, deg = 7`), immediately yielding
   certified cryptographic theorems for `aesSbox`, `sm4Sbox`, and all tower-field inverters,
   plus direct certification of `fidesDillon` (`δ = 2` APN!, `NL = 24`, `deg = 4`).
-/

namespace SboxAES108

/-! ### Exact Mathematical Cryptographic Predicates -/

def Bijective {n : Nat} (f : BitVec n → BitVec n) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def Involutory {n : Nat} (f : BitVec n → BitVec n) : Prop :=
  ∀ x, f (f x) = x

/-- Exact count of `x : BitVec n` satisfying `p x = true`. -/
def countBV (n : Nat) (p : BitVec n → Bool) : Nat :=
  sumPow2 0 n (fun k => if p (BitVec.ofNat n k) then 1 else 0)

/-- Exact DDT entry `#{x : BitVec n | f(x) ⊕ f(x ⊕ dx) = dy}`. -/
def ddtCount {n : Nat} (f : BitVec n → BitVec n) (dx dy : BitVec n) : Nat :=
  countBV n (fun x => (f x ^^^ f (x ^^^ dx)) == dy)

/-- Exact differential uniformity `δ`: every nonzero `dx` and every `dy` has
    `ddtCount f dx dy ≤ δ`, and some `(dx ≠ 0, dy)` achieves equality `= δ`. -/
def DiffUniform {n : Nat} (f : BitVec n → BitVec n) (δ : Nat) : Prop :=
  (∀ dx : BitVec n, dx ≠ 0 → ∀ dy : BitVec n, ddtCount f dx dy ≤ δ) ∧
  (∃ dx : BitVec n, dx ≠ 0 ∧ ∃ dy : BitVec n, ddtCount f dx dy = δ)

/-- Hamming weight of the lowest `k` bits of `v`. -/
def popcountNat : Nat → Nat → Nat
  | 0, _     => 0
  | k + 1, v => (if v.testBit k then 1 else 0) + popcountNat k v

/-- Exact $\mathbb{F}_2$ inner product `⟨a, b⟩ = popcount(a ∧ b) mod 2`. -/
def dotParity {n : Nat} (a b : BitVec n) : Bool :=
  (popcountNat n (a &&& b).toNat % 2) == 1

/-- Number of inputs `x` where `⟨a, x⟩ ≠ ⟨b, f(x)⟩`. -/
def walshDisagreeCount {n : Nat} (f : BitVec n → BitVec n) (a b : BitVec n) : Nat :=
  countBV n (fun x => xor (dotParity a x) (dotParity b (f x)))

/-- Exact integer Walsh-Hadamard coefficient
    `W_f(a, b) = ∑_{x ∈ F_2^n} (-1)^{⟨a, x⟩ ⊕ ⟨b, f(x)⟩} = 2^n - 2 · #{x | ⟨a, x⟩ ≠ ⟨b, f(x)⟩}`. -/
def walshCoeff {n : Nat} (f : BitVec n → BitVec n) (a b : BitVec n) : Int :=
  (2 ^ n : Int) - 2 * (walshDisagreeCount f a b : Int)

/-- Exact nonlinearity `nl`: `max_{a, b ≠ 0} |W_f(a, b)| = 2^n - 2 · nl`. -/
def Nonlinearity {n : Nat} (f : BitVec n → BitVec n) (nl : Nat) : Prop :=
  (∀ a b : BitVec n, b ≠ 0 → (walshCoeff f a b).natAbs ≤ 2 ^ n - 2 * nl) ∧
  (∃ a b : BitVec n, b ≠ 0 ∧ (walshCoeff f a b).natAbs = 2 ^ n - 2 * nl)

/-- Exact ANF coefficient of monomial `mask` in coordinate bit `bit` of `f`
    (via Möbius sum `⨁_{x ⊆ mask} (f x)[bit]`). -/
def anfCoeff {n : Nat} (f : BitVec n → BitVec n) (bit : Nat) (mask : BitVec n) : Bool :=
  xorPow2 0 n (fun k =>
    let x := BitVec.ofNat n k
    if (x &&& mask) == x then (f x).getLsbD bit else false)

/-- Exact algebraic degree `d`: every nonzero ANF monomial has weight `≤ d`,
    and some nonzero ANF monomial has weight `= d`. -/
def AlgDegree {n : Nat} (f : BitVec n → BitVec n) (d : Nat) : Prop :=
  (∀ bit < n, ∀ mask : BitVec n, anfCoeff f bit mask = true → popcountNat n mask.toNat ≤ d) ∧
  (∃ bit < n, ∃ mask : BitVec n, anfCoeff f bit mask = true ∧ popcountNat n mask.toNat = d)

/-! ### Extensionality & Basic Helpers -/

theorem bijective_congr {n : Nat} {f g : BitVec n → BitVec n} (h : ∀ x, f x = g x) :
    Bijective f → Bijective g := by
  rintro ⟨hinj, hsurj⟩
  refine ⟨fun x y hxy => hinj x y (by rw [h, h, hxy]), fun y => ?_⟩
  rcases hsurj y with ⟨x, hx⟩
  exact ⟨x, by rw [← h, hx]⟩

theorem involutory_congr {n : Nat} {f g : BitVec n → BitVec n} (h : ∀ x, f x = g x) :
    Involutory f → Involutory g := by
  intro hinv x; rw [← h, ← h, hinv]

theorem countBV_congr (n : Nat) (p q : BitVec n → Bool) (h : ∀ x, p x = q x) :
    countBV n p = countBV n q := by
  suffices ∀ lo m, sumPow2 lo m (fun k => if p (BitVec.ofNat n k) then 1 else 0) =
      sumPow2 lo m (fun k => if q (BitVec.ofNat n k) then 1 else 0) from this 0 n
  intro lo m
  induction m generalizing lo with
  | zero => simp [sumPow2, h]
  | succ k ih => simp only [sumPow2, ih]

theorem diffUniform_congr {n : Nat} {f g : BitVec n → BitVec n} {δ : Nat}
    (h : ∀ x, f x = g x) : DiffUniform f δ → DiffUniform g δ := by
  have hc : ∀ dx dy, ddtCount g dx dy = ddtCount f dx dy := fun dx dy =>
    countBV_congr n _ _ (fun x => by rw [h, h])
  rintro ⟨hle, ⟨dx, hdx, dy, hdy⟩⟩
  exact ⟨fun dx' hdx' dy' => by rw [hc]; exact hle dx' hdx' dy',
         ⟨dx, hdx, dy, by rw [hc]; exact hdy⟩⟩

theorem nonlinearity_congr {n : Nat} {f g : BitVec n → BitVec n} {nl : Nat}
    (h : ∀ x, f x = g x) : Nonlinearity f nl → Nonlinearity g nl := by
  have hc : ∀ a b, walshCoeff g a b = walshCoeff f a b := fun a b => by
    simp only [walshCoeff, walshDisagreeCount]
    have hcnt : countBV n (fun x => xor (dotParity a x) (dotParity b (g x))) =
        countBV n (fun x => xor (dotParity a x) (dotParity b (f x))) :=
      countBV_congr n _ _ (fun x => by rw [h])
    rw [hcnt]
  rintro ⟨hle, ⟨a, b, hb, hab⟩⟩
  exact ⟨fun a' b' hb' => by rw [hc]; exact hle a' b' hb',
         ⟨a, b, hb, by rw [hc]; exact hab⟩⟩

theorem algDegree_congr {n : Nat} {f g : BitVec n → BitVec n} {d : Nat}
    (h : ∀ x, f x = g x) : AlgDegree f d → AlgDegree g d := by
  have hc : ∀ bit mask, anfCoeff g bit mask = anfCoeff f bit mask := by
    intro bit mask
    suffices ∀ lo m, xorPow2 lo m (fun k =>
        let x := BitVec.ofNat n k; if (x &&& mask) == x then (g x).getLsbD bit else false) =
      xorPow2 lo m (fun k =>
        let x := BitVec.ofNat n k; if (x &&& mask) == x then (f x).getLsbD bit else false) from this 0 n
    intro lo m; induction m generalizing lo with
    | zero =>
      simp only [xorPow2]
      by_cases hcond : ((BitVec.ofNat n lo &&& mask) == BitVec.ofNat n lo) = true
      · simp [hcond, h]
      · simp [hcond]
    | succ k ih => simp only [xorPow2, ih]
  rintro ⟨hle, ⟨bit, hbit, mask, hm, hw⟩⟩
  exact ⟨fun b hb m hm' => hle b hb m (by rw [← hc]; exact hm'),
         ⟨bit, hbit, mask, by rw [hc]; exact hm, hw⟩⟩

theorem bijective_of_inv {n : Nat} (f g : BitVec n → BitVec n)
    (hl : ∀ x, g (f x) = x) (hr : ∀ y, f (g y) = y) : Bijective f :=
  ⟨fun x y hxy => by rw [← hl x, hxy, hl y], fun y => ⟨g y, hr y⟩⟩

theorem bijective_of_involutory {n : Nat} (f : BitVec n → BitVec n)
    (h : Involutory f) : Bijective f :=
  bijective_of_inv f f h h

/-! ### Bijection Re-Indexing & Complement Lemmas for `countBV` -/

private theorem sumPow2_eq_foldl (lo m : Nat) (g : Nat → Nat) :
    sumPow2 lo m g = (List.range (2 ^ m)).foldl (fun acc j => acc + g (lo + j)) 0 := by
  have hshift : ∀ (l : List Nat) (init : Nat) (f : Nat → Nat),
      l.foldl (fun acc j => acc + f j) init = init + l.foldl (fun acc j => acc + f j) 0 := by
    intro l
    induction l with
    | nil => intro init f; simp
    | cons hd tl ih =>
      intro init f
      simp only [List.foldl]
      rw [ih (init + f hd) f, ih (0 + f hd) f]
      omega
  induction m generalizing lo with
  | zero => simp [sumPow2, List.range_succ]
  | succ k ih =>
    simp only [sumPow2, ih]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [hpow, List.range_add, List.foldl_append, List.foldl_map]
    have hfn : (fun acc y => acc + g (lo + (2 ^ k + y))) = (fun acc y => acc + g (lo + 2 ^ k + y)) := by
      funext acc y; congr 1; congr 1; omega
    rw [hfn]
    exact (hshift (List.range (2 ^ k)) _ (fun y => g (lo + 2 ^ k + y))).symm

private theorem countBV_eq_filter_length (n : Nat) (p : BitVec n → Bool) :
    countBV n p = ((List.range (2 ^ n)).filter (fun k => p (BitVec.ofNat n k))).length := by
  simp only [countBV, sumPow2_eq_foldl, Nat.zero_add]
  suffices ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc j => acc + if p (BitVec.ofNat n j) then 1 else 0) init =
      init + (l.filter (fun k => p (BitVec.ofNat n k))).length from by
    simpa using this (List.range (2 ^ n)) 0
  intro l
  induction l with
  | nil => intro init; simp
  | cons hd tl ih =>
    intro init
    simp only [List.foldl, List.filter]
    cases hp : p (BitVec.ofNat n hd)
    · simp [ih]
    · simp only [↓reduceIte, List.length_cons, ih]; omega

theorem countBV_le (n : Nat) (p : BitVec n → Bool) : countBV n p ≤ 2 ^ n := by
  rw [countBV_eq_filter_length]
  have h1 := List.length_filter_le (fun k => p (BitVec.ofNat n k)) (List.range (2 ^ n))
  simpa using h1

theorem countBV_not (n : Nat) (p : BitVec n → Bool) :
    countBV n (fun x => !p x) = 2 ^ n - countBV n p := by
  suffices countBV n (fun x => !p x) + countBV n p = 2 ^ n by omega
  have hadd : ∀ lo m,
      sumPow2 lo m (fun k => if !p (BitVec.ofNat n k) then 1 else 0) +
      sumPow2 lo m (fun k => if p (BitVec.ofNat n k) then 1 else 0) = 2 ^ m := by
    intro lo m
    induction m generalizing lo with
    | zero =>
      simp only [sumPow2, Nat.pow_zero]
      cases p (BitVec.ofNat n lo) <;> rfl
    | succ k ih =>
      simp only [sumPow2]
      have h1 := ih lo
      have h2 := ih (lo + 2 ^ k)
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      omega
  exact hadd 0 n

private theorem nodup_map_of_inj_on {α β : Type} (f : α → β) (l : List α)
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) :
    (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons hd tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, hxtl, hfx⟩
      have heq := hinj x (List.mem_cons_of_mem hd hxtl) hd (List.mem_cons_self ..) hfx
      exact hnd.1 (heq ▸ hxtl)
    · exact ih hnd.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem hd ha) b (List.mem_cons_of_mem hd hb))

/-- **Bijection Invariance of `countBV`**. -/
theorem countBV_bijective {n : Nat} (φ : BitVec n → BitVec n) (hφ : Bijective φ)
    (p : BitVec n → Bool) :
    countBV n (fun x => p (φ x)) = countBV n p := by
  rw [countBV_eq_filter_length, countBV_eq_filter_length]
  rcases hφ with ⟨hinj, hsurj⟩
  let l := List.range (2 ^ n)
  let m := l.map (fun k => (φ (BitVec.ofNat n k)).toNat)
  have hm_perm : m.Perm l := by
    have hnd_l : l.Nodup := List.nodup_range
    have hnd_m : m.Nodup := by
      apply nodup_map_of_inj_on _ l hnd_l
      intro a ha b hb hab
      simp only [l, List.mem_range] at ha hb
      have hbv : φ (BitVec.ofNat n a) = φ (BitVec.ofNat n b) := BitVec.eq_of_toNat_eq hab
      have heq := hinj _ _ hbv
      have htn := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at htn
      exact htn
    rw [List.perm_ext_iff_of_nodup hnd_m hnd_l]
    intro y
    constructor
    · intro hy
      rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
      exact List.mem_range.mpr (BitVec.isLt _)
    · intro hy
      have hylt : y < 2 ^ n := List.mem_range.mp hy
      rcases hsurj (BitVec.ofNat n y) with ⟨x, hx⟩
      refine List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr x.isLt, ?_⟩
      have hof : BitVec.ofNat n x.toNat = x := BitVec.eq_of_toNat_eq (by simp)
      rw [hof, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hylt]
  have hfilt := hm_perm.filter (fun k => p (BitVec.ofNat n k))
  have hlen := hfilt.length_eq
  rw [← hlen]
  simp only [m, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro k _
  have hof : BitVec.ofNat n (φ (BitVec.ofNat n k)).toNat = φ (BitVec.ofNat n k) :=
    BitVec.eq_of_toNat_eq (by simp)
  simp [hof]

/-! ### `dotParity` Bilinearity & Adjoint Structure -/

private theorem popcountNat_parity_xor (k u v : Nat) :
    (popcountNat k (u ^^^ v) % 2 == 1) =
    xor (popcountNat k u % 2 == 1) (popcountNat k v % 2 == 1) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [popcountNat, Nat.testBit_xor]
    have h1 : ∀ (b : Bool) (m : Nat), (((if b then 1 else 0) + m) % 2 == 1) = xor b (m % 2 == 1) := by
      intro b m
      have : m % 2 = 0 ∨ m % 2 = 1 := by omega
      cases b <;> rcases this with h | h <;> simp [Nat.add_mod, h]
    rw [h1, h1, h1, ih]
    cases u.testBit j <;> cases v.testBit j <;>
    cases (popcountNat j u % 2 == 1) <;> cases (popcountNat j v % 2 == 1) <;> rfl

theorem dotParity_comm {n : Nat} (a b : BitVec n) : dotParity a b = dotParity b a := by
  simp only [dotParity, BitVec.and_comm]

theorem dotParity_xor_right {n : Nat} (a x y : BitVec n) :
    dotParity a (x ^^^ y) = xor (dotParity a x) (dotParity a y) := by
  simp only [dotParity]
  have h : (a &&& (x ^^^ y)).toNat = (a &&& x).toNat ^^^ (a &&& y).toNat := by
    rw [← BitVec.toNat_xor]
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_and, BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
  rw [h, popcountNat_parity_xor]

theorem dotParity_xor_left {n : Nat} (a b x : BitVec n) :
    dotParity (a ^^^ b) x = xor (dotParity a x) (dotParity b x) := by
  rw [dotParity_comm (a ^^^ b) x, dotParity_xor_right, dotParity_comm x a, dotParity_comm x b]

/-! ### Invertible Linear Maps & Affine-Equivalence Invariance -/

structure LinIso (n : Nat) where
  fn        : BitVec n → BitVec n
  inv       : BitVec n → BitVec n
  xor_eq    : ∀ x y, fn (x ^^^ y) = fn x ^^^ fn y
  left_inv  : ∀ x, inv (fn x) = x
  right_inv : ∀ y, fn (inv y) = y

theorem LinIso.bijective {n : Nat} (L : LinIso n) : Bijective L.fn :=
  bijective_of_inv L.fn L.inv L.left_inv L.right_inv

theorem LinIso.map_zero {n : Nat} (L : LinIso n) : L.fn 0#n = 0#n := by
  have h := L.xor_eq 0#n 0#n
  rw [BitVec.xor_self] at h
  have h2 := congrArg (· ^^^ L.fn 0#n) h
  rw [BitVec.xor_self] at h2
  rw [BitVec.zero_xor] at h2
  exact h2.symm

theorem LinIso.eq_zero_iff {n : Nat} (L : LinIso n) (x : BitVec n) : L.fn x = 0#n ↔ x = 0#n := by
  constructor
  · intro hx
    have h := congrArg L.inv hx
    rw [L.left_inv] at h
    have h0 : L.inv 0#n = 0#n := by
      have hm := L.map_zero
      have := congrArg L.inv hm
      rw [L.left_inv] at this
      exact this.symm
    rw [h0] at h
    exact h
  · rintro rfl; exact L.map_zero

def linTranspose {n : Nat} (L : BitVec n → BitVec n) (b : BitVec n) : BitVec n :=
  bvOfFn n (fun i => dotParity b (L (BitVec.ofNat n (1 <<< i))))

theorem dotParity_linTranspose8 (L : LinIso 8) (b x : BitVec 8) :
    dotParity b (L.fn x) = dotParity (linTranspose L.fn b) x := by
  have hdot_e : ∀ (i : Nat), i < 8 → ∀ (v : BitVec 8), dotParity v (basis8 i) = v.getLsbD i := by
    have hall : allPow2 0 3 (fun j => allBV 8 (fun w => dotParity w (basis8 j) == w.getLsbD j)) = true := rfl
    intro i hi v
    exact beq_iff_eq.mp (allBV_sound 8 _ (all8_sound _ hall i hi) v)
  have hbasis : ∀ (i : Nat), i < 8 → dotParity b (L.fn (basis8 i)) = dotParity (linTranspose L.fn b) (basis8 i) := by
    intro i hi
    rw [hdot_e i hi, linTranspose, getLsbD_bvOfFn]
    simp [hi, basis8]
  have hzero : ∀ v : BitVec 8, dotParity v 0#8 = false := fun v => by simp [dotParity, popcountNat]
  have hterm : ∀ (i : Nat), i < 8 → ∀ (flag : Bool),
      dotParity b (L.fn (if flag then basis8 i else 0#8)) =
      dotParity (linTranspose L.fn b) (if flag then basis8 i else 0#8) := by
    intro i hi flag
    cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte, L.map_zero, hzero]
    · exact hbasis i hi
  rw [bv8_basis_decomp x]
  simp only [L.xor_eq, dotParity_xor_right]
  simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
    hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]

theorem linTranspose8_eq_zero_iff (L : LinIso 8) (b : BitVec 8) :
    linTranspose L.fn b = 0#8 ↔ b = 0#8 := by
  constructor
  · intro h0
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hdot_e : ∀ (v : BitVec 8), dotParity v (basis8 i) = v.getLsbD i := by
      have hall : allPow2 0 3 (fun j => allBV 8 (fun w => dotParity w (basis8 j) == w.getLsbD j)) = true := rfl
      intro v; exact beq_iff_eq.mp (allBV_sound 8 _ (all8_sound _ hall i hi) v)
    have h1 := dotParity_linTranspose8 L b (L.inv (basis8 i))
    rw [L.right_inv, h0] at h1
    have hzero : dotParity 0#8 (L.inv (basis8 i)) = false := by simp [dotParity, popcountNat]
    rw [hzero] at h1
    rw [← hdot_e b, h1]
    simp
  · rintro rfl
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [linTranspose, getLsbD_bvOfFn]
    simp [hi, dotParity, popcountNat]

theorem linTranspose8_surj (L : LinIso 8) (y : BitVec 8) :
    ∃ b : BitVec 8, linTranspose L.fn b = y := by
  refine ⟨linTranspose L.inv y, ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hdot_e : ∀ (v : BitVec 8), dotParity v (basis8 i) = v.getLsbD i := by
    have hall : allPow2 0 3 (fun j => allBV 8 (fun w => dotParity w (basis8 j) == w.getLsbD j)) = true := rfl
    intro v; exact beq_iff_eq.mp (allBV_sound 8 _ (all8_sound _ hall i hi) v)
  have L_inv_xor : ∀ u v, L.inv (u ^^^ v) = L.inv u ^^^ L.inv v := by
    intro u v
    apply L.bijective.1
    rw [L.right_inv, L.xor_eq, L.right_inv, L.right_inv]
  let LinvIso : LinIso 8 := ⟨L.inv, L.fn, L_inv_xor, L.right_inv, L.left_inv⟩
  rw [← hdot_e, ← dotParity_linTranspose8 L _ (basis8 i)]
  have h2 := dotParity_linTranspose8 LinvIso y (L.fn (basis8 i))
  simp only [LinvIso, L.left_inv] at h2
  rw [← h2, hdot_e]

theorem affine_equiv_bijective {n : Nat} (f g : BitVec n → BitVec n)
    (Lin Lout : LinIso n) (cin cout : BitVec n)
    (heq : ∀ x, g x = Lout.fn (f (Lin.fn x ^^^ cin)) ^^^ cout)
    (hf : Bijective f) : Bijective g := by
  rcases hf with ⟨hinj, hsurj⟩
  constructor
  · intro x y hxy
    rw [heq, heq] at hxy
    have h1 : Lout.fn (f (Lin.fn x ^^^ cin)) = Lout.fn (f (Lin.fn y ^^^ cin)) := by
      have := congrArg (· ^^^ cout) hxy
      simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
    have h2 : f (Lin.fn x ^^^ cin) = f (Lin.fn y ^^^ cin) := Lout.bijective.1 _ _ h1
    have h3 : Lin.fn x ^^^ cin = Lin.fn y ^^^ cin := hinj _ _ h2
    have h4 : Lin.fn x = Lin.fn y := by
      have := congrArg (· ^^^ cin) h3
      simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using this
    exact Lin.bijective.1 _ _ h4
  · intro y
    rcases hsurj (Lout.inv (y ^^^ cout)) with ⟨u, hu⟩
    refine ⟨Lin.inv (u ^^^ cin), ?_⟩
    rw [heq, Lin.right_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, hu,
      Lout.right_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem affine_equiv_diffUniform {n : Nat} (f g : BitVec n → BitVec n)
    (Lin Lout : LinIso n) (cin cout : BitVec n) (δ : Nat)
    (heq : ∀ x, g x = Lout.fn (f (Lin.fn x ^^^ cin)) ^^^ cout)
    (hf : DiffUniform f δ) : DiffUniform g δ := by
  have hddt : ∀ dx dy, ddtCount g dx dy = ddtCount f (Lin.fn dx) (Lout.inv dy) := by
    intro dx dy
    unfold ddtCount
    let φ : BitVec n → BitVec n := fun x => Lin.fn x ^^^ cin
    let φInv : BitVec n → BitVec n := fun u => Lin.inv (u ^^^ cin)
    have hφ : Bijective φ := bijective_of_inv φ φInv
      (fun x => by simp [φ, φInv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, Lin.left_inv])
      (fun u => by simp [φ, φInv, Lin.right_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
    symm
    rw [← countBV_bijective φ hφ]
    symm
    apply countBV_congr
    intro x
    have h1 : g x ^^^ g (x ^^^ dx) = Lout.fn (f (φ x) ^^^ f (φ x ^^^ Lin.fn dx)) := by
      rw [heq x, heq (x ^^^ dx), Lin.xor_eq]
      have harg : (Lin.fn x ^^^ Lin.fn dx) ^^^ cin = φ x ^^^ Lin.fn dx := by
        simp only [φ]; ac_rfl
      rw [harg]
      have hcout : (Lout.fn (f (φ x)) ^^^ cout) ^^^ (Lout.fn (f (φ x ^^^ Lin.fn dx)) ^^^ cout) =
          Lout.fn (f (φ x)) ^^^ Lout.fn (f (φ x ^^^ Lin.fn dx)) := by
        have : (Lout.fn (f (φ x)) ^^^ cout) ^^^ (Lout.fn (f (φ x ^^^ Lin.fn dx)) ^^^ cout) =
            (Lout.fn (f (φ x)) ^^^ Lout.fn (f (φ x ^^^ Lin.fn dx))) ^^^ (cout ^^^ cout) := by ac_rfl
        rw [this, BitVec.xor_self, BitVec.xor_zero]
      rw [hcout, ← Lout.xor_eq]
    rw [h1]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h; rw [← h, Lout.left_inv]
    · intro h; rw [h, Lout.right_inv]
  rcases hf with ⟨hle, ⟨dx, hdx, dy, hdy⟩⟩
  constructor
  · intro dx' hdx' dy'
    rw [hddt]
    have hne : Lin.fn dx' ≠ 0#n := fun h0 => hdx' ((Lin.eq_zero_iff dx').mp h0)
    exact hle (Lin.fn dx') hne (Lout.inv dy')
  · refine ⟨Lin.inv dx, ?_, Lout.fn dy, ?_⟩
    · intro h0
      have := congrArg Lin.fn h0
      rw [Lin.right_inv] at this
      have hm : Lin.fn 0 = 0 := Lin.map_zero
      rw [hm] at this
      exact hdx this
    · rw [hddt, Lin.right_inv, Lout.left_inv]; exact hdy

theorem affine_equiv_nonlinearity8 (f g : BitVec 8 → BitVec 8)
    (Lin Lout : LinIso 8) (cin cout : BitVec 8) (nl : Nat)
    (heq : ∀ x, g x = Lout.fn (f (Lin.fn x ^^^ cin)) ^^^ cout)
    (hf : Nonlinearity f nl) : Nonlinearity g nl := by
  have Lin_inv_xor : ∀ u v, Lin.inv (u ^^^ v) = Lin.inv u ^^^ Lin.inv v := by
    intro u v; apply Lin.bijective.1
    rw [Lin.right_inv, Lin.xor_eq, Lin.right_inv, Lin.right_inv]
  let LinInv : LinIso 8 := ⟨Lin.inv, Lin.fn, Lin_inv_xor, Lin.right_inv, Lin.left_inv⟩
  have hbxor4 : ∀ p q r s : Bool, xor (xor p q) (xor r s) = xor (xor q s) (xor p r) := by
    intro p q r s; cases p <;> cases q <;> cases r <;> cases s <;> rfl
  have hwalsh : ∀ a b,
      (walshCoeff g a b).natAbs =
      (walshCoeff f (linTranspose LinInv.fn a) (linTranspose Lout.fn b)).natAbs := by
    intro a b
    let φ : BitVec 8 → BitVec 8 := fun u => Lin.inv (u ^^^ cin)
    let φInv : BitVec 8 → BitVec 8 := fun x => Lin.fn x ^^^ cin
    have hφ : Bijective φ := bijective_of_inv φ φInv
      (fun u => by simp [φ, φInv, Lin.right_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])
      (fun x => by simp [φ, φInv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, Lin.left_inv])
    let cflag : Bool := xor (dotParity (linTranspose LinInv.fn a) cin) (dotParity b cout)
    have hpoint : ∀ u : BitVec 8,
        xor (dotParity a (φ u)) (dotParity b (g (φ u))) =
        xor cflag (xor (dotParity (linTranspose LinInv.fn a) u) (dotParity (linTranspose Lout.fn b) (f u))) := by
      intro u
      have h1 : dotParity a (φ u) = xor (dotParity (linTranspose LinInv.fn a) u) (dotParity (linTranspose LinInv.fn a) cin) := by
        change dotParity a (LinInv.fn (u ^^^ cin)) = _
        rw [dotParity_linTranspose8 LinInv a (u ^^^ cin), dotParity_xor_right]
      have h2 : dotParity b (g (φ u)) = xor (dotParity (linTranspose Lout.fn b) (f u)) (dotParity b cout) := by
        rw [heq (φ u)]
        have harg : Lin.fn (φ u) ^^^ cin = u := by
          simp [φ, Lin.right_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        rw [harg, dotParity_xor_right, dotParity_linTranspose8 Lout b (f u)]
      rw [h1, h2]
      exact hbxor4 _ _ _ _
    have hcnt : walshDisagreeCount g a b =
        countBV 8 (fun u => xor cflag (xor (dotParity (linTranspose LinInv.fn a) u) (dotParity (linTranspose Lout.fn b) (f u)))) := by
      unfold walshDisagreeCount
      rw [← countBV_bijective φ hφ]
      exact countBV_congr 8 _ _ hpoint
    cases hc : cflag
    · have hc0 : walshDisagreeCount g a b = walshDisagreeCount f (linTranspose LinInv.fn a) (linTranspose Lout.fn b) := by
        rw [hcnt, hc]; exact countBV_congr 8 _ _ (fun u => by simp)
      simp [walshCoeff, hc0]
    · have hc1 : walshDisagreeCount g a b = 256 - walshDisagreeCount f (linTranspose LinInv.fn a) (linTranspose Lout.fn b) := by
        rw [hcnt, hc]
        have hnot := countBV_not 8 (fun u => xor (dotParity (linTranspose LinInv.fn a) u) (dotParity (linTranspose Lout.fn b) (f u)))
        have hcon : countBV 8 (fun u => xor true (xor (dotParity (linTranspose LinInv.fn a) u) (dotParity (linTranspose Lout.fn b) (f u)))) =
            countBV 8 (fun u => !(xor (dotParity (linTranspose LinInv.fn a) u) (dotParity (linTranspose Lout.fn b) (f u)))) :=
          countBV_congr 8 _ _ (fun u => by simp)
        rw [hcon, hnot]; rfl
      have hle : walshDisagreeCount f (linTranspose LinInv.fn a) (linTranspose Lout.fn b) ≤ 256 :=
        countBV_le 8 _
      simp only [walshCoeff, hc1]
      have hneg : ((2 ^ 8 : Int) - 2 * ((256 - walshDisagreeCount f (linTranspose LinInv.fn a) (linTranspose Lout.fn b) : Nat) : Int)) =
          -((2 ^ 8 : Int) - 2 * (walshDisagreeCount f (linTranspose LinInv.fn a) (linTranspose Lout.fn b) : Int)) := by
        omega
      rw [hneg, Int.natAbs_neg]
  rcases hf with ⟨hle, ⟨a, b, hb, hab⟩⟩
  constructor
  · intro a' b' hb'
    rw [hwalsh]
    have hne : linTranspose Lout.fn b' ≠ 0#8 := fun h0 => hb' ((linTranspose8_eq_zero_iff Lout b').mp h0)
    exact hle _ _ hne
  · rcases linTranspose8_surj LinInv a with ⟨a', ha'⟩
    rcases linTranspose8_surj Lout b with ⟨b', hb'⟩
    refine ⟨a', b', ?_, ?_⟩
    · intro h0; subst h0
      have h0eq : linTranspose Lout.fn 0 = 0 := (linTranspose8_eq_zero_iff Lout 0#8).mpr rfl
      rw [h0eq] at hb'; exact hb hb'.symm
    · rw [hwalsh, ha', hb']; exact hab

def mkLinIso8 (cols invCols : Fin 8 → BitVec 8)
    (hl : allBV 8 (fun x => applyLin8 invCols (applyLin8 cols x) == x) = true)
    (hr : allBV 8 (fun y => applyLin8 cols (applyLin8 invCols y) == y) = true) : LinIso 8 where
  fn := applyLin8 cols
  inv := applyLin8 invCols
  xor_eq := applyLin8_xor cols
  left_inv := fun x => beq_iff_eq.mp (allBV_sound 8 _ hl x)
  right_inv := fun y => beq_iff_eq.mp (allBV_sound 8 _ hr y)

/-! ### Sound SWAR DDT Verification (8-bit and 6-bit) -/

def ddtPackLoop (n : Nat) (f : BitVec n → BitVec n) (dx : BitVec n) (lo : Nat) : Nat → Nat
  | 0 =>
    let x := BitVec.ofNat n lo
    1 <<< (10 * (f x ^^^ f (x ^^^ dx)).toNat)
  | k + 1 => ddtPackLoop n f dx lo k + ddtPackLoop n f dx (lo + 2 ^ k) k

private theorem packLanes10_single (n : Nat) (y : BitVec n) (l r : Nat) (hb : l + 2 ^ r ≤ 2 ^ n) :
    packLanes10 l r (fun dy => if y == BitVec.ofNat n dy then 1 else 0) =
    if l ≤ y.toNat ∧ y.toNat < l + 2 ^ r then 1 <<< (10 * y.toNat) else 0 := by
  induction r generalizing l with
  | zero =>
    simp only [packLanes10, Nat.pow_zero]
    have hlt : l < 2 ^ n := by simp at hb; omega
    by_cases h : y.toNat = l
    · have hbv : (y == BitVec.ofNat n l) = true := by
        rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; simp [h, Nat.mod_eq_of_lt hlt]
      simp [hbv, h]
    · have hbv : (y == BitVec.ofNat n l) = false := by
        cases hq : (y == BitVec.ofNat n l)
        · rfl
        · exfalso
          have heq := beq_iff_eq.mp hq
          have := congrArg BitVec.toNat heq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
          exact h this
      have hcond : ¬ (l ≤ y.toNat ∧ y.toNat < l + 1) := by omega
      simp [hbv, hcond]
  | succ j ih =>
    simp only [packLanes10]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    rw [ih l (by omega), ih (l + 2 ^ j) (by omega)]
    by_cases h1 : l ≤ y.toNat ∧ y.toNat < l + 2 ^ j
    · have h2 : ¬ (l + 2 ^ j ≤ y.toNat ∧ y.toNat < l + 2 ^ j + 2 ^ j) := by omega
      have h3 : l ≤ y.toNat ∧ y.toNat < l + 2 ^ (j + 1) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : l + 2 ^ j ≤ y.toNat ∧ y.toNat < l + 2 ^ j + 2 ^ j
      · have h3 : l ≤ y.toNat ∧ y.toNat < l + 2 ^ (j + 1) := by omega
        simp [h2, h3]
      · have h3 : ¬ (l ≤ y.toNat ∧ y.toNat < l + 2 ^ (j + 1)) := by omega
        simp [h1, h2, h3]

theorem ddtPackLoop_eq_packLanes10 (n : Nat) (f : BitVec n → BitVec n) (dx : BitVec n)
    (lo m : Nat) :
    ddtPackLoop n f dx lo m =
    packLanes10 0 n (fun dy =>
      sumPow2 lo m (fun k =>
        if (f (BitVec.ofNat n k) ^^^ f (BitVec.ofNat n k ^^^ dx)) == BitVec.ofNat n dy then 1 else 0)) := by
  induction m generalizing lo with
  | zero =>
    simp only [ddtPackLoop, sumPow2]
    let y := f (BitVec.ofNat n lo) ^^^ f (BitVec.ofNat n lo ^^^ dx)
    have h := packLanes10_single n y 0 n (by omega)
    have hy : 0 ≤ y.toNat ∧ y.toNat < 0 + 2 ^ n := ⟨Nat.zero_le _, by simpa using y.isLt⟩
    simp only [hy, and_self, ↓reduceIte] at h
    exact h.symm
  | succ k ih =>
    simp only [ddtPackLoop, ih, packLanes10_add, sumPow2]

def ddtPack8Tbl (tbl : Nat) (dx : Nat) (lo : Nat) : Nat → Nat
  | 0 =>
    let y1 := (tbl >>> (8 * lo)) &&& 0xff
    let y2 := (tbl >>> (8 * (lo ^^^ dx))) &&& 0xff
    1 <<< (10 * (y1 ^^^ y2))
  | k + 1 => ddtPack8Tbl tbl dx lo k + ddtPack8Tbl tbl dx (lo + 2 ^ k) k

def ddtPack6Tbl (tbl : Nat) (dx : Nat) (lo : Nat) : Nat → Nat
  | 0 =>
    let y1 := (tbl >>> (8 * lo)) &&& 0x3f
    let y2 := (tbl >>> (8 * (lo ^^^ dx))) &&& 0x3f
    1 <<< (10 * (y1 ^^^ y2))
  | k + 1 => ddtPack6Tbl tbl dx lo k + ddtPack6Tbl tbl dx (lo + 2 ^ k) k

private theorem ddtPack8Tbl_eq (f : BitVec 8 → BitVec 8) (tbl : Nat)
    (htbl : ∀ x : BitVec 8, (tbl >>> (8 * x.toNat)) &&& 0xff = (f x).toNat)
    (dx : BitVec 8) (lo m : Nat) (hb : lo + 2 ^ m ≤ 256) :
    ddtPack8Tbl tbl dx.toNat lo m = ddtPackLoop 8 f dx lo m := by
  induction m generalizing lo with
  | zero =>
    simp only [ddtPack8Tbl, ddtPackLoop]
    have hlo : lo < 256 := by simp at hb; omega
    have h1 := htbl (BitVec.ofNat 8 lo)
    have h2 := htbl (BitVec.ofNat 8 lo ^^^ dx)
    have hto1 : (BitVec.ofNat 8 lo).toNat = lo := by simp [Nat.mod_eq_of_lt hlo]
    have hto2 : (BitVec.ofNat 8 lo ^^^ dx).toNat = lo ^^^ dx.toNat := by
      simp [BitVec.toNat_xor, hto1]
    rw [hto1] at h1
    rw [hto2] at h2
    rw [h1, h2, BitVec.toNat_xor]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [ddtPack8Tbl, ddtPackLoop, ih lo (by omega), ih (lo + 2 ^ k) (by omega)]

private theorem ddtPack6Tbl_eq (f : BitVec 6 → BitVec 6) (tbl : Nat)
    (htbl : ∀ x : BitVec 6, (tbl >>> (8 * x.toNat)) &&& 0x3f = (f x).toNat)
    (dx : BitVec 6) (lo m : Nat) (hb : lo + 2 ^ m ≤ 64) :
    ddtPack6Tbl tbl dx.toNat lo m = ddtPackLoop 6 f dx lo m := by
  induction m generalizing lo with
  | zero =>
    simp only [ddtPack6Tbl, ddtPackLoop]
    have hlo : lo < 64 := by simp at hb; omega
    have h1 := htbl (BitVec.ofNat 6 lo)
    have h2 := htbl (BitVec.ofNat 6 lo ^^^ dx)
    have hto1 : (BitVec.ofNat 6 lo).toNat = lo := by simp [Nat.mod_eq_of_lt hlo]
    have hto2 : (BitVec.ofNat 6 lo ^^^ dx).toNat = lo ^^^ dx.toNat := by
      simp [BitVec.toNat_xor, hto1]
    rw [hto1] at h1
    rw [hto2] at h2
    rw [h1, h2, BitVec.toNat_xor]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [ddtPack6Tbl, ddtPackLoop, ih lo (by omega), ih (lo + 2 ^ k) (by omega)]

/-- **Pure-Kernel 8-bit DDT Soundness Theorem** (single-pass SWAR check!). -/
theorem diffUniform_of_ddtPack8 (f : BitVec 8 → BitVec 8) (tbl : Nat) (δ : Nat) (hδ : δ ≤ 256)
    (htbl : allBV 8 (fun x => ((tbl >>> (8 * x.toNat)) &&& 0xff) == (f x).toNat) = true)
    (hswar : allPow2 0 8 (fun dx =>
      if dx == 0 then true
      else (((512 + δ) * onesMask10_256 - ddtPack8Tbl tbl dx 0 8) &&& signMask10_256) == signMask10_256) = true)
    (dxW dyW : BitVec 8) (hdxW : dxW ≠ 0#8) (hw : ddtCount f dxW dyW = δ) :
    DiffUniform f δ := by
  refine ⟨?_, ⟨dxW, hdxW, dyW, hw⟩⟩
  intro dx hdx dy
  have htbl' : ∀ x : BitVec 8, (tbl >>> (8 * x.toNat)) &&& 0xff = (f x).toNat :=
    fun x => beq_iff_eq.mp (allBV_sound 8 _ htbl x)
  have hne : dx.toNat ≠ 0 := fun h0 => hdx (BitVec.eq_of_toNat_eq h0)
  have hchk := allPow2_sound 0 8 _ hswar dx.toNat (Nat.zero_le _) (by simpa using dx.isLt)
  have hbeq0 : (dx.toNat == 0) = false := beq_false_of_ne hne
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk
  rw [ddtPack8Tbl_eq f tbl htbl' dx 0 8 (by decide), ddtPackLoop_eq_packLanes10] at hchk
  rw [onesMask10_256_eq, signMask10_256_eq] at hchk
  have hres := swar_hi_bound_sound 8 δ (fun k => ddtCount f dx (BitVec.ofNat 8 k)) hδ
    (fun k _ => countBV_le 8 _) hchk dy.toNat dy.isLt
  simpa using hres

/-- **Pure-Kernel 6-bit DDT Soundness Theorem** (single-pass SWAR check!). -/
theorem diffUniform_of_ddtPack6 (f : BitVec 6 → BitVec 6) (tbl : Nat) (δ : Nat) (hδ : δ ≤ 64)
    (htbl : allBV 6 (fun x => ((tbl >>> (8 * x.toNat)) &&& 0x3f) == (f x).toNat) = true)
    (hswar : allPow2 0 6 (fun dx =>
      if dx == 0 then true
      else (((512 + δ) * onesMask10_64 - ddtPack6Tbl tbl dx 0 6) &&& signMask10_64) == signMask10_64) = true)
    (dxW dyW : BitVec 6) (hdxW : dxW ≠ 0#6) (hw : ddtCount f dxW dyW = δ) :
    DiffUniform f δ := by
  refine ⟨?_, ⟨dxW, hdxW, dyW, hw⟩⟩
  intro dx hdx dy
  have htbl' : ∀ x : BitVec 6, (tbl >>> (8 * x.toNat)) &&& 0x3f = (f x).toNat :=
    fun x => beq_iff_eq.mp (allBV_sound 6 _ htbl x)
  have hne : dx.toNat ≠ 0 := fun h0 => hdx (BitVec.eq_of_toNat_eq h0)
  have hchk := allPow2_sound 0 6 _ hswar dx.toNat (Nat.zero_le _) (by simpa using dx.isLt)
  have hbeq0 : (dx.toNat == 0) = false := beq_false_of_ne hne
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk
  rw [ddtPack6Tbl_eq f tbl htbl' dx 0 6 (by decide), ddtPackLoop_eq_packLanes10] at hchk
  rw [onesMask10_64_eq, signMask10_64_eq] at hchk
  have hle256 : ∀ k, k < 64 → ddtCount f dx (BitVec.ofNat 6 k) ≤ 256 := fun k _ =>
    Nat.le_trans (countBV_le 6 _) (by decide)
  have hres := swar_hi_bound_sound 6 δ (fun k => ddtCount f dx (BitVec.ofNat 6 k)) (by omega)
    hle256 hchk dy.toNat dy.isLt
  simpa using hres

/-! ### Sound Kronecker-SWAR Walsh-Hadamard Verification (8-bit and 6-bit) -/

def kronTerm8 (x : Nat) (bit : Bool) : Nat :=
  let xh := x >>> 4
  let xl := x &&& 15
  if bit then
    negMask4K xh * row4K xl + posMask4K xh * invRow4K xl
  else
    posMask4K xh * row4K xl + negMask4K xh * invRow4K xl

def walshSum8 (tt : Nat) (lo : Nat) : Nat → Nat
  | 0     => kronTerm8 lo (((tt >>> lo) &&& 1) == 1)
  | k + 1 => walshSum8 tt lo k + walshSum8 tt (lo + 2 ^ k) k

def kronTerm6 (x : Nat) (bit : Bool) : Nat :=
  let xh := x >>> 3
  let xl := x &&& 7
  if bit then
    negMask3K xh * row3K xl + posMask3K xh * invRow3K xl
  else
    posMask3K xh * row3K xl + negMask3K xh * invRow3K xl

def walshSum6 (tt : Nat) (lo : Nat) : Nat → Nat
  | 0     => kronTerm6 lo (((tt >>> lo) &&& 1) == 1)
  | k + 1 => walshSum6 tt lo k + walshSum6 tt (lo + 2 ^ k) k

/-- Algebraically decompose `packLanes10 0 8 g` into 16 blocks of 16 lanes (Kronecker factorization). -/
private theorem packLanes10_split_blocks (b1 b2 : Nat) (g : Nat → Nat) :
    packLanes10 0 (b1 + b2) g =
    sumPow2 0 b1 (fun ah => packLanes10 0 b2 (fun al => g (ah * 2 ^ b2 + al)) <<< (10 * (ah * 2 ^ b2))) := by
  have hshift : ∀ (lo m base : Nat) (f : Nat → Nat),
      packLanes10 (base + lo) m f = packLanes10 lo m (fun j => f (base + j)) <<< (10 * base) := by
    intro lo m base f
    induction m generalizing lo with
    | zero =>
      simp only [packLanes10, Nat.shiftLeft_eq, Nat.mul_assoc, ← Nat.pow_add]
      congr 2; omega
    | succ k ih =>
      simp only [packLanes10, Nat.shiftLeft_eq, Nat.add_mul]
      have h1 := ih lo
      have h2 := ih (lo + 2 ^ k)
      have hadd : base + (lo + 2 ^ k) = base + lo + 2 ^ k := by omega
      rw [hadd] at h2
      simp only [Nat.shiftLeft_eq] at h1 h2
      rw [h1, h2]
  suffices ∀ (l r : Nat),
      packLanes10 (l * 2 ^ b2) (r + b2) g =
      sumPow2 l r (fun ah => packLanes10 0 b2 (fun al => g (ah * 2 ^ b2 + al)) <<< (10 * (ah * 2 ^ b2))) from by
    simpa using this 0 b1
  intro l r
  induction r generalizing l with
  | zero =>
    simp only [Nat.zero_add, sumPow2]
    have := hshift 0 b2 (l * 2 ^ b2) g
    simpa using this
  | succ k ih =>
    have hr : k + 1 + b2 = (k + b2) + 1 := by omega
    rw [hr, packLanes10, sumPow2, ih l]
    have harg : l * 2 ^ b2 + 2 ^ (k + b2) = (l + 2 ^ k) * 2 ^ b2 := by
      rw [Nat.pow_add, Nat.add_mul]
    rw [harg, ih (l + 2 ^ k)]

private theorem row4K_eq (j : Nat) (hj : j < 16) :
    row4K j = packLanes10 0 4 (fun al => if dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 j) then 1 else 0) := by
  have hall : allPow2 0 4 (fun jj =>
    row4K jj == packLanes10 0 4 (fun al => if dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 jj) then 1 else 0)) = true := rfl
  exact beq_iff_eq.mp (allPow2_sound 0 4 _ hall j (Nat.zero_le _) (by omega))

private theorem invRow4K_eq (j : Nat) (hj : j < 16) :
    invRow4K j = packLanes10 0 4 (fun al => if !dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 j) then 1 else 0) := by
  have hall : allPow2 0 4 (fun jj =>
    invRow4K jj == packLanes10 0 4 (fun al => if !dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 jj) then 1 else 0)) = true := rfl
  exact beq_iff_eq.mp (allPow2_sound 0 4 _ hall j (Nat.zero_le _) (by omega))

private theorem posMask4K_eq (j : Nat) (hj : j < 16) :
    posMask4K j = sumPow2 0 4 (fun ah => if !dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 j) then 1 <<< (160 * ah) else 0) := by
  have hall : allPow2 0 4 (fun jj =>
    posMask4K jj == sumPow2 0 4 (fun ah => if !dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 jj) then 1 <<< (160 * ah) else 0)) = true := rfl
  exact beq_iff_eq.mp (allPow2_sound 0 4 _ hall j (Nat.zero_le _) (by omega))

private theorem negMask4K_eq (j : Nat) (hj : j < 16) :
    negMask4K j = sumPow2 0 4 (fun ah => if dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 j) then 1 <<< (160 * ah) else 0) := by
  have hall : allPow2 0 4 (fun jj =>
    negMask4K jj == sumPow2 0 4 (fun ah => if dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 jj) then 1 <<< (160 * ah) else 0)) = true := rfl
  exact beq_iff_eq.mp (allPow2_sound 0 4 _ hall j (Nat.zero_le _) (by omega))

private theorem kron8_block_eq (xh xl : Nat) (hxh : xh < 16) (hxl : xl < 16) (bit : Bool) :
    (if bit then negMask4K xh * row4K xl + posMask4K xh * invRow4K xl
     else posMask4K xh * row4K xl + negMask4K xh * invRow4K xl) =
    sumPow2 0 4 (fun ah =>
      packLanes10 0 4 (fun al =>
        if xor (xor (dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 xh))
                    (dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 xl))) bit then 1 else 0) <<< (10 * (ah * 16))) := by
  have hsum_mul : ∀ (lo m c : Nat) (f : Nat → Nat), sumPow2 lo m f * c = sumPow2 lo m (fun k => f k * c) := by
    intro lo m c f; induction m generalizing lo with
    | zero => rfl
    | succ k ih => simp only [sumPow2, Nat.add_mul, ih]
  have hsum_add : ∀ (lo m : Nat) (f1 f2 : Nat → Nat), sumPow2 lo m f1 + sumPow2 lo m f2 = sumPow2 lo m (fun k => f1 k + f2 k) := by
    intro lo m f1 f2; induction m generalizing lo with
    | zero => rfl
    | succ k ih => simp only [sumPow2]; have h1 := ih lo; have h2 := ih (lo + 2 ^ k); omega
  have hsum_congr : ∀ (lo m : Nat) (f1 f2 : Nat → Nat), (∀ k, f1 k = f2 k) → sumPow2 lo m f1 = sumPow2 lo m f2 := by
    intro lo m f1 f2 hf; induction m generalizing lo with
    | zero => exact hf lo
    | succ k ih => simp only [sumPow2, ih]
  have hlane : ∀ (p b : Bool) (ah : Nat),
      ((if xor p b then 1 <<< (160 * ah) else 0) * invRow4K xl +
       (if !(xor p b) then 1 <<< (160 * ah) else 0) * row4K xl) =
      packLanes10 0 4 (fun al =>
        if xor (xor p (dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 xl))) b then 1 else 0) <<< (10 * (ah * 16)) := by
    intro p b ah
    have h160 : 10 * (ah * 16) = 160 * ah := by omega
    rw [h160, row4K_eq xl hxl, invRow4K_eq xl hxl]
    cases p <;> cases b <;>
    (simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
       Nat.zero_mul, Nat.add_zero, Nat.zero_add, Nat.shiftLeft_eq, Nat.one_mul];
     rw [Nat.mul_comm]; apply congrArg (· * 2 ^ (160 * ah)); apply packLanes10_congr; intro al _ _;
     cases dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 xl) <;> rfl)
  rw [posMask4K_eq xh hxh, negMask4K_eq xh hxh]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, hsum_mul, hsum_add]
    apply hsum_congr; intro ah
    rw [Nat.add_comm]
    simpa [Bool.xor_false] using hlane (dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 xh)) false ah
  · simp only [↓reduceIte, hsum_mul, hsum_add]
    apply hsum_congr; intro ah
    rw [Nat.add_comm]
    have hnot : ∀ p : Bool, (!p) = xor p true := fun p => by cases p <;> rfl
    have hnot2 : ∀ p : Bool, p = !(xor p true) := fun p => by cases p <;> rfl
    simpa [← hnot, ← hnot2] using hlane (dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 xh)) true ah

private theorem dotParity8_split (ah al xh xl : Nat) (hah : ah < 16) (hal : al < 16) (hxh : xh < 16) (hxl : xl < 16) :
    dotParity (BitVec.ofNat 8 (ah * 16 + al)) (BitVec.ofNat 8 (xh * 16 + xl)) =
    xor (dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 xh))
        (dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 xl)) := by
  have hsplit : ∀ k v1 v2 : Nat, v1 < 16 → v2 < 16 →
      (popcountNat 8 (v1 * 16 + v2) % 2 == 1) = xor (popcountNat 4 v1 % 2 == 1) (popcountNat 4 v2 % 2 == 1) := by
    intro _ v1 v2 hv1 hv2
    have hall : allPow2 0 4 (fun a => allPow2 0 4 (fun b =>
      (popcountNat 8 (a * 16 + b) % 2 == 1) == xor (popcountNat 4 a % 2 == 1) (popcountNat 4 b % 2 == 1))) = true := rfl
    exact beq_iff_eq.mp (allPow2_sound 0 4 _ (allPow2_sound 0 4 _ hall v1 (Nat.zero_le _) (by omega)) v2 (Nat.zero_le _) (by omega))
  have hand : (BitVec.ofNat 8 (ah * 16 + al) &&& BitVec.ofNat 8 (xh * 16 + xl)).toNat =
      (BitVec.ofNat 4 ah &&& BitVec.ofNat 4 xh).toNat * 16 + (BitVec.ofNat 4 al &&& BitVec.ofNat 4 xl).toNat := by
    have hlt1 : ah * 16 + al < 256 := by omega
    have hlt2 : xh * 16 + xl < 256 := by omega
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2,
      Nat.mod_eq_of_lt hah, Nat.mod_eq_of_lt hal, Nat.mod_eq_of_lt hxh, Nat.mod_eq_of_lt hxl]
    have hmul : ∀ u v : Nat, u < 16 → v < 16 → (u * 16 + v) = (u <<< 4) ||| v := by
      intro u v hu hv
      have hall : allPow2 0 4 (fun a => allPow2 0 4 (fun b => a * 16 + b == (a <<< 4) ||| b)) = true := rfl
      exact beq_iff_eq.mp (allPow2_sound 0 4 _ (allPow2_sound 0 4 _ hall u (Nat.zero_le _) (by omega)) v (Nat.zero_le _) (by omega))
    rw [hmul ah al hah hal, hmul xh xl hxh hxl,
        hmul (ah &&& xh) (al &&& xl) (Nat.lt_of_le_of_lt Nat.and_le_left hah) (Nat.lt_of_le_of_lt Nat.and_le_left hal)]
    apply Nat.eq_of_testBit_eq; intro t
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases ht : t < 4
    · have hge : ¬ (4 ≤ t) := by omega
      simp [hge]
    · have hge : 4 ≤ t := by omega
      have hpow : 16 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega : 0 < 2) hge
      have ha0 : al.testBit t = false := testBit_false_of_lt (by omega)
      have hx0 : xl.testBit t = false := testBit_false_of_lt (by omega)
      simp [hge, ha0, hx0]
  simp only [dotParity, hand]
  exact hsplit 0 _ _ (BitVec.isLt _) (BitVec.isLt _)

/-- Certified 8-bit Kronecker-product identity (instantaneous `< 5ms` via 4-bit factorization!). -/
theorem kronTerm8_eq_pack (x : Nat) (hx : x < 256) (bit : Bool) :
    kronTerm8 x bit =
    packLanes10 0 8 (fun a => if xor (dotParity (BitVec.ofNat 8 a) (BitVec.ofNat 8 x)) bit then 1 else 0) := by
  have hx_mod16 : x &&& 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
  have hx_eq : x = (x >>> 4) * 16 + (x &&& 15) := by
    have h1 : x >>> 4 = x / 16 := Nat.shiftRight_eq_div_pow x 4
    omega
  have hxh : x >>> 4 < 16 := by rw [Nat.shiftRight_eq_div_pow]; omega
  have hxl : x &&& 15 < 16 := by rw [hx_mod16]; omega
  have hx_bv : BitVec.ofNat 8 x = BitVec.ofNat 8 ((x >>> 4) * 16 + (x &&& 15)) := by rw [← hx_eq]
  unfold kronTerm8
  rw [kron8_block_eq (x >>> 4) (x &&& 15) hxh hxl bit]
  have hsp := packLanes10_split_blocks 4 4 (fun a => if xor (dotParity (BitVec.ofNat 8 a) (BitVec.ofNat 8 x)) bit then 1 else 0)
  change _ = packLanes10 0 (4 + 4) (fun a => if xor (dotParity (BitVec.ofNat 8 a) (BitVec.ofNat 8 x)) bit then 1 else 0)
  rw [hsp]
  suffices ∀ l r, l + 2 ^ r ≤ 16 →
      sumPow2 l r (fun ah => packLanes10 0 4 (fun al =>
        if xor (xor (dotParity (BitVec.ofNat 4 ah) (BitVec.ofNat 4 (x >>> 4)))
                    (dotParity (BitVec.ofNat 4 al) (BitVec.ofNat 4 (x &&& 15)))) bit then 1 else 0) <<< (10 * (ah * 16))) =
      sumPow2 l r (fun ah => packLanes10 0 4 (fun al =>
        if xor (dotParity (BitVec.ofNat 8 (ah * 16 + al)) (BitVec.ofNat 8 x)) bit then 1 else 0) <<< (10 * (ah * 16))) from
    this 0 4 (by decide)
  intro l r hr
  induction r generalizing l with
  | zero =>
    simp only [sumPow2]
    have hl : l < 16 := by simp at hr; omega
    apply congrArg (· <<< (10 * (l * 16)))
    apply packLanes10_congr; intro al _ hal
    have hal' : al < 16 := by omega
    rw [hx_bv, dotParity8_split l al (x >>> 4) (x &&& 15) hl hal' hxh hxl]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [sumPow2, ih l (by omega), ih (l + 2 ^ k) (by omega)]

/-- Certified 6-bit Kronecker-product identity on all 64 inputs × 2 bit values (fast `~50ms`!). -/
theorem kronTerm6_eq_pack (x : Nat) (hx : x < 64) (bit : Bool) :
    kronTerm6 x bit =
    packLanes10 0 6 (fun a => if xor (dotParity (BitVec.ofNat 6 a) (BitVec.ofNat 6 x)) bit then 1 else 0) := by
  have h : allPow2 0 6 (fun k =>
      (kronTerm6 k false == packLanes10 0 6 (fun a => if xor (dotParity (BitVec.ofNat 6 a) (BitVec.ofNat 6 k)) false then 1 else 0)) &&
      (kronTerm6 k true  == packLanes10 0 6 (fun a => if xor (dotParity (BitVec.ofNat 6 a) (BitVec.ofNat 6 k)) true  then 1 else 0))) = true := rfl
  have hk := allPow2_sound 0 6 _ h x (Nat.zero_le _) (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq] at hk
  cases bit
  · exact hk.1
  · exact hk.2

theorem walshSum8_eq_pack (f : BitVec 8 → BitVec 8) (b : BitVec 8) (tt : Nat)
    (htt : ∀ x : BitVec 8, ((tt >>> x.toNat) &&& 1 == 1) = dotParity b (f x))
    (lo m : Nat) (hb : lo + 2 ^ m ≤ 256) :
    walshSum8 tt lo m =
    packLanes10 0 8 (fun a =>
      sumPow2 lo m (fun k => if xor (dotParity (BitVec.ofNat 8 a) (BitVec.ofNat 8 k)) (dotParity b (f (BitVec.ofNat 8 k))) then 1 else 0)) := by
  induction m generalizing lo with
  | zero =>
    have hlo : lo < 256 := by simp at hb; omega
    simp only [walshSum8, sumPow2]
    have hbit := htt (BitVec.ofNat 8 lo)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo] at hbit
    rw [hbit, kronTerm8_eq_pack lo hlo]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [walshSum8, ih lo (by omega), ih (lo + 2 ^ k) (by omega), packLanes10_add, sumPow2]

theorem walshSum6_eq_pack (f : BitVec 6 → BitVec 6) (b : BitVec 6) (tt : Nat)
    (htt : ∀ x : BitVec 6, ((tt >>> x.toNat) &&& 1 == 1) = dotParity b (f x))
    (lo m : Nat) (hb : lo + 2 ^ m ≤ 64) :
    walshSum6 tt lo m =
    packLanes10 0 6 (fun a =>
      sumPow2 lo m (fun k => if xor (dotParity (BitVec.ofNat 6 a) (BitVec.ofNat 6 k)) (dotParity b (f (BitVec.ofNat 6 k))) then 1 else 0)) := by
  induction m generalizing lo with
  | zero =>
    have hlo : lo < 64 := by simp at hb; omega
    simp only [walshSum6, sumPow2]
    have hbit := htt (BitVec.ofNat 6 lo)
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlo] at hbit
    rw [hbit, kronTerm6_eq_pack lo hlo]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [walshSum6, ih lo (by omega), ih (lo + 2 ^ k) (by omega), packLanes10_add, sumPow2]

def combineSlicesNat (n : Nat) (slices : List (BitVec (2 ^ n))) (b : Nat) : Nat :=
  (List.range n).foldl (fun acc i => if b.testBit i then acc ^^^ (slices.getD i 0).toNat else acc) 0

private theorem combineSlicesNat_testBit (n : Nat) (f : BitVec n → BitVec n)
    (slices : List (BitVec (2 ^ n))) (hs : slices = Circuit.funcToSlices n f)
    (b x : BitVec n) :
    ((combineSlicesNat n slices b.toNat >>> x.toNat) &&& 1 == 1) = dotParity b (f x) := by
  have hx : x.toNat < 2 ^ n := x.isLt
  have hbit_eq : ∀ v : Nat, ((v >>> x.toNat) &&& 1 == 1) = v.testBit x.toNat := by
    intro v; simp [Nat.testBit, Nat.and_one_is_mod]
  rw [hbit_eq]
  have hs_i : ∀ i, i < n → ((slices.getD i 0).toNat).testBit x.toNat = (f x).getLsbD i := by
    intro i hi
    rw [hs, Circuit.funcToSlices]
    have hget : ((List.range n).map (fun j =>
        bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD j))).getD i 0 =
        bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD i) := by
      simp [List.getD, hi]
    rw [hget]
    change (bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD i)).getLsbD x.toNat = _
    rw [getLsbD_bvOfFnPow2]
    have hof : BitVec.ofNat n x.toNat = x := BitVec.eq_of_toNat_eq (by simp)
    simp [hx, hof]
  suffices ∀ k, k ≤ n →
      (((List.range k).foldl (fun acc i => if b.toNat.testBit i then acc ^^^ (slices.getD i 0).toNat else acc) 0).testBit x.toNat) =
      (popcountNat k (b &&& f x).toNat % 2 == 1) from this n (Nat.le_refl n)
  intro k hk
  induction k with
  | zero => simp [popcountNat]
  | succ j ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl, popcountNat]
    have hprev := ih (by omega)
    have hbi : b.toNat.testBit j = b.getLsbD j := rfl
    have hfx : (b &&& f x).toNat.testBit j = (b.getLsbD j && (f x).getLsbD j) := by
      change (b &&& f x).getLsbD j = _; simp [BitVec.getLsbD_and]
    rw [hfx]
    cases hb : b.toNat.testBit j
    · simp only [Bool.false_eq_true, ↓reduceIte, hbi ▸ hb, Bool.false_and, Nat.zero_add]
      exact hprev
    · simp only [↓reduceIte, Nat.testBit_xor, hprev, hs_i j (by omega), hbi ▸ hb, Bool.true_and]
      cases (f x).getLsbD j
      · simp
      · simp only [↓reduceIte]
        have hmod : popcountNat j (b &&& f x).toNat % 2 = 0 ∨ popcountNat j (b &&& f x).toNat % 2 = 1 := by omega
        rcases hmod with h | h
        · have h1 : (1 + popcountNat j (b &&& f x).toNat) % 2 = 1 := by omega
          rw [h, h1]; rfl
        · have h1 : (1 + popcountNat j (b &&& f x).toNat) % 2 = 0 := by omega
          rw [h, h1]; rfl

/-- **Pure-Kernel 8-bit Nonlinearity Soundness Theorem** (Kronecker-SWAR!). -/
theorem nonlinearity_of_walsh8 (f : BitVec 8 → BitVec 8)
    (slices : List (BitVec 256)) (hs : slices = Circuit.funcToSlices 8 f)
    (nl : Nat) (hnl : nl ≤ 128)
    (hswar : allPow2 0 8 (fun b =>
      if b == 0 then true
      else
        let h := walshSum8 (combineSlicesNat 8 slices b) 0 8
        ((((512 + (256 - nl)) * onesMask10_256 - h) &&& signMask10_256) == signMask10_256) &&
        (((h + (512 - nl) * onesMask10_256) &&& signMask10_256) == signMask10_256)) = true)
    (aW bW : BitVec 8) (hbW : bW ≠ 0#8) (hw : (walshCoeff f aW bW).natAbs = 256 - 2 * nl) :
    Nonlinearity f nl := by
  refine ⟨?_, ⟨aW, bW, hbW, hw⟩⟩
  intro a b hb
  have hne : b.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq h0)
  have hchk := allPow2_sound 0 8 _ hswar b.toNat (Nat.zero_le _) (by simpa using b.isLt)
  have hbeq0 : (b.toNat == 0) = false := beq_false_of_ne hne
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
  have hsum : walshSum8 (combineSlicesNat 8 slices b.toNat) 0 8 =
      packLanes10 0 8 (fun k => walshDisagreeCount f (BitVec.ofNat 8 k) b) :=
    walshSum8_eq_pack f b _ (combineSlicesNat_testBit 8 f slices hs b) 0 8 (by decide)
  rw [hsum, onesMask10_256_eq, signMask10_256_eq] at hchk
  have hhi := swar_hi_bound_sound 8 (256 - nl) (fun k => walshDisagreeCount f (BitVec.ofNat 8 k) b)
    (by omega) (fun k _ => countBV_le 8 _) hchk.1 a.toNat a.isLt
  have hlo := swar_lo_bound_sound 8 nl (fun k => walshDisagreeCount f (BitVec.ofNat 8 k) b)
    (by omega) (fun k _ => countBV_le 8 _) hchk.2 a.toNat a.isLt
  have hof : BitVec.ofNat 8 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)
  rw [hof] at hhi hlo
  simp only [walshCoeff]
  omega

/-- Factored inner 160-bit row sum for a fixed high nibble `xh ∈ 0..15` (ZERO big-int multiplications!). -/
def walshRowSum (tt xh lo : Nat) : Nat → Bool → Nat
  | 0, inv =>
    let bit := ((tt >>> (xh * 16 + lo)) &&& 1) == 1
    if xor bit inv then invRow4K lo else row4K lo
  | k + 1, inv =>
    walshRowSum tt xh lo k inv + walshRowSum tt xh (lo + 2 ^ k) k inv

/-- 16× faster factored Kronecker-SWAR Walsh sum (only 32 big-int multiplications instead of 512). -/
def walshBlockSum (tt lo : Nat) : Nat → Nat
  | 0 =>
    posMask4K lo * walshRowSum tt lo 0 4 false +
    negMask4K lo * walshRowSum tt lo 0 4 true
  | k + 1 =>
    walshBlockSum tt lo k + walshBlockSum tt (lo + 2 ^ k) k

private theorem walshRowSum_eq_walshSum8 (tt xh lo m : Nat) (hbound : lo + 2 ^ m ≤ 16) :
    posMask4K xh * walshRowSum tt xh lo m false +
    negMask4K xh * walshRowSum tt xh lo m true =
    walshSum8 tt (xh * 16 + lo) m := by
  induction m generalizing lo with
  | zero =>
    have hlo : lo < 16 := by simp at hbound; omega
    have hhi : (xh * 16 + lo) >>> 4 = xh := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hlow : (xh * 16 + lo) &&& 15 = lo := by
      have h15 : (15 : Nat) = 2 ^ 4 - 1 := rfl
      rw [h15, Nat.and_two_pow_sub_one_eq_mod]; omega
    simp only [walshRowSum, walshSum8, kronTerm8, hhi, hlow]
    cases (((tt >>> (xh * 16 + lo)) &&& 1) == 1)
    · simp
    · simp [Nat.add_comm]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    simp only [walshRowSum, walshSum8, Nat.mul_add]
    have h1 := ih lo (by omega)
    have h2 := ih (lo + 2 ^ k) (by omega)
    have hidx : xh * 16 + (lo + 2 ^ k) = xh * 16 + lo + 2 ^ k := by omega
    rw [hidx] at h2
    omega

private theorem walshBlockSum_eq (tt lo m : Nat) (hbound : lo + 2 ^ m ≤ 16) :
    walshBlockSum tt lo m = walshSum8 tt (lo * 16) (m + 4) := by
  induction m generalizing lo with
  | zero =>
    simpa [walshBlockSum] using walshRowSum_eq_walshSum8 tt lo 0 4 (by decide)
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have h1 := ih lo (by omega)
    have h2 := ih (lo + 2 ^ k) (by omega)
    have hshift : (lo + 2 ^ k) * 16 = lo * 16 + 2 ^ (k + 4) := by
      have h16 : (16 : Nat) = 2 ^ 4 := rfl
      rw [Nat.add_mul, h16, ← Nat.pow_add]
    rw [hshift] at h2
    have hstep : k + 1 + 4 = (k + 4) + 1 := by omega
    rw [hstep, walshSum8, walshBlockSum, h1, h2]

theorem walshBlockSum_eq_walshSum8 (tt : Nat) :
    walshBlockSum tt 0 4 = walshSum8 tt 0 8 := by
  simpa using walshBlockSum_eq tt 0 4 (by decide)

/-- **Fast Factored Pure-Kernel 8-bit Nonlinearity Soundness Theorem** (16× fewer big-int muls!). -/
theorem nonlinearity_of_walsh8Fast (f : BitVec 8 → BitVec 8)
    (slices : List (BitVec 256)) (hs : slices = Circuit.funcToSlices 8 f)
    (nl : Nat) (hnl : nl ≤ 128)
    (hswar : allPow2 0 8 (fun b =>
      if b == 0 then true
      else
        let h := walshBlockSum (combineSlicesNat 8 slices b) 0 4
        ((((512 + (256 - nl)) * onesMask10_256 - h) &&& signMask10_256) == signMask10_256) &&
        (((h + (512 - nl) * onesMask10_256) &&& signMask10_256) == signMask10_256)) = true)
    (aW bW : BitVec 8) (hbW : bW ≠ 0#8) (hw : (walshCoeff f aW bW).natAbs = 256 - 2 * nl) :
    Nonlinearity f nl := by
  apply nonlinearity_of_walsh8 f slices hs nl hnl _ aW bW hbW hw
  have hfn : ∀ b,
      (if b == 0 then true
       else
         let h := walshSum8 (combineSlicesNat 8 slices b) 0 8
         ((((512 + (256 - nl)) * onesMask10_256 - h) &&& signMask10_256) == signMask10_256) &&
         (((h + (512 - nl) * onesMask10_256) &&& signMask10_256) == signMask10_256)) =
      (if b == 0 then true
       else
         let h := walshBlockSum (combineSlicesNat 8 slices b) 0 4
         ((((512 + (256 - nl)) * onesMask10_256 - h) &&& signMask10_256) == signMask10_256) &&
         (((h + (512 - nl) * onesMask10_256) &&& signMask10_256) == signMask10_256)) := by
    intro b; simp only [walshBlockSum_eq_walshSum8]
  simpa only [hfn] using hswar

/-- **Table-Backed Factored Pure-Kernel 8-bit Nonlinearity Soundness Theorem** (zero `combineSlicesNat` re-evaluation!). -/
theorem nonlinearity_of_walsh8Table (f : BitVec 8 → BitVec 8)
    (slices : List (BitVec 256)) (hs : slices = Circuit.funcToSlices 8 f)
    (tts : Array (Array Nat))
    (htts : allPow2 0 8 (fun b => Circuit.get16 tts b 0 == combineSlicesNat 8 slices b) = true)
    (nl : Nat) (hnl : nl ≤ 128)
    (hswar : allPow2 0 8 (fun b =>
      if b == 0 then true
      else
        let h := walshBlockSum (Circuit.get16 tts b 0) 0 4
        ((((512 + (256 - nl)) * onesMask10_256 - h) &&& signMask10_256) == signMask10_256) &&
        (((h + (512 - nl) * onesMask10_256) &&& signMask10_256) == signMask10_256)) = true)
    (aW bW : BitVec 8) (hbW : bW ≠ 0#8) (hw : (walshCoeff f aW bW).natAbs = 256 - 2 * nl) :
    Nonlinearity f nl := by
  refine ⟨?_, ⟨aW, bW, hbW, hw⟩⟩
  intro a b hb
  have hne : b.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq h0)
  have hchk := allPow2_sound 0 8 _ hswar b.toNat (Nat.zero_le _) (by simpa using b.isLt)
  have htt := beq_iff_eq.mp (allPow2_sound 0 8 _ htts b.toNat (Nat.zero_le _) (by simpa using b.isLt))
  have hbeq0 : (b.toNat == 0) = false := beq_false_of_ne hne
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
  rw [htt, walshBlockSum_eq_walshSum8] at hchk
  have hsum : walshSum8 (combineSlicesNat 8 slices b.toNat) 0 8 =
      packLanes10 0 8 (fun k => walshDisagreeCount f (BitVec.ofNat 8 k) b) :=
    walshSum8_eq_pack f b _ (combineSlicesNat_testBit 8 f slices hs b) 0 8 (by decide)
  rw [hsum, onesMask10_256_eq, signMask10_256_eq] at hchk
  have hhi := swar_hi_bound_sound 8 (256 - nl) (fun k => walshDisagreeCount f (BitVec.ofNat 8 k) b)
    (by omega) (fun k _ => countBV_le 8 _) hchk.1 a.toNat a.isLt
  have hlo := swar_lo_bound_sound 8 nl (fun k => walshDisagreeCount f (BitVec.ofNat 8 k) b)
    (by omega) (fun k _ => countBV_le 8 _) hchk.2 a.toNat a.isLt
  have hof : BitVec.ofNat 8 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)
  rw [hof] at hhi hlo
  simp only [walshCoeff]
  omega

/-- **Pure-Kernel 6-bit Nonlinearity Soundness Theorem** (Kronecker-SWAR!). -/
theorem nonlinearity_of_walsh6 (f : BitVec 6 → BitVec 6)
    (slices : List (BitVec 64)) (hs : slices = Circuit.funcToSlices 6 f)
    (nl : Nat) (hnl : nl ≤ 32)
    (hswar : allPow2 0 6 (fun b =>
      if b == 0 then true
      else
        let h := walshSum6 (combineSlicesNat 6 slices b) 0 6
        ((((512 + (64 - nl)) * onesMask10_64 - h) &&& signMask10_64) == signMask10_64) &&
        (((h + (512 - nl) * onesMask10_64) &&& signMask10_64) == signMask10_64)) = true)
    (aW bW : BitVec 6) (hbW : bW ≠ 0#6) (hw : (walshCoeff f aW bW).natAbs = 64 - 2 * nl) :
    Nonlinearity f nl := by
  refine ⟨?_, ⟨aW, bW, hbW, hw⟩⟩
  intro a b hb
  have hne : b.toNat ≠ 0 := fun h0 => hb (BitVec.eq_of_toNat_eq h0)
  have hchk := allPow2_sound 0 6 _ hswar b.toNat (Nat.zero_le _) (by simpa using b.isLt)
  have hbeq0 : (b.toNat == 0) = false := beq_false_of_ne hne
  simp only [hbeq0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hchk
  have hsum : walshSum6 (combineSlicesNat 6 slices b.toNat) 0 6 =
      packLanes10 0 6 (fun k => walshDisagreeCount f (BitVec.ofNat 6 k) b) :=
    walshSum6_eq_pack f b _ (combineSlicesNat_testBit 6 f slices hs b) 0 6 (by decide)
  rw [hsum, onesMask10_64_eq, signMask10_64_eq] at hchk
  have hle256 : ∀ k, k < 64 → walshDisagreeCount f (BitVec.ofNat 6 k) b ≤ 256 := fun k _ =>
    Nat.le_trans (countBV_le 6 _) (by decide)
  have hhi := swar_hi_bound_sound 6 (64 - nl) (fun k => walshDisagreeCount f (BitVec.ofNat 6 k) b)
    (by omega) hle256 hchk.1 a.toNat a.isLt
  have hlo := swar_lo_bound_sound 6 nl (fun k => walshDisagreeCount f (BitVec.ofNat 6 k) b)
    (by omega) hle256 hchk.2 a.toNat a.isLt
  have hof : BitVec.ofNat 6 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)
  rw [hof] at hhi hlo
  simp only [walshCoeff]
  omega

/-! ### Sound Bit-Sliced Möbius ANF Transform (`AlgDegree` in < 2 ms!) -/

def mobiusMask (n s : Nat) : Nat :=
  natOfBitsPow2 0 n (fun k => !k.testBit s)

def mobiusStage (n s : Nat) (tt : Nat) : Nat :=
  tt ^^^ ((tt &&& mobiusMask n s) <<< (1 <<< s))

def mobiusLoop (n : Nat) : Nat → Nat → Nat
  | 0, tt     => tt
  | k + 1, tt => mobiusStage n k (mobiusLoop n k tt)

private theorem sub_div_self {m d : Nat} (hd : 0 < d) (hge : d ≤ m) :
    (m - d) / d = m / d - 1 := by
  have h1 : 1 ≤ m / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have h := congrArg (· / d) (Nat.sub_add_cancel hge)
  rw [Nat.add_div_right _ hd] at h
  omega

private theorem sub_two_pow_testBit_eq {m s : Nat} (hbs : m.testBit s = true) (i : Nat) :
    (m - 2 ^ s).testBit i = if i = s then false else m.testBit i := by
  have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hge : 2 ^ s ≤ m := by
    rcases Nat.lt_or_ge m (2 ^ s) with hlt | hge
    · exact absurd (testBit_false_of_lt hlt) (by rw [hbs]; decide)
    · exact hge
  by_cases hi : i = s
  · subst hi
    simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    rw [sub_div_self hpos hge]
    rw [Nat.testBit_eq_decide_div_mod_eq] at hbs
    have hm1 : m / 2 ^ i % 2 = 1 := of_decide_eq_true hbs
    have h1 : 1 ≤ m / 2 ^ i := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have : (m / 2 ^ i - 1) % 2 = 0 := by omega
    simp [this]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hsum : (m - 2 ^ s) + 2 ^ s = m := Nat.sub_add_cancel hge
    by_cases hlt : i < s
    · have hfac : 2 ^ s = 2 ^ (s - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
      have hdiv : (m - 2 ^ s) / 2 ^ i + 2 ^ (s - i) = m / 2 ^ i := by
        have h' := congrArg (· / 2 ^ i) hsum
        have h2 : (m - 2 ^ s + 2 ^ (s - i) * 2 ^ i) / 2 ^ i = (m - 2 ^ s) / 2 ^ i + 2 ^ (s - i) :=
          Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))
        rw [← hfac] at h2
        rw [← h2]; exact h'
      have heven : 2 ∣ 2 ^ (s - i) := by
        cases hd : s - i with
        | zero => omega
        | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ d)
      rcases heven with ⟨r, hr⟩
      have : (m - 2 ^ s) / 2 ^ i % 2 = m / 2 ^ i % 2 := by omega
      rw [this]
    · have hgt : s < i := by omega
      have hposi : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have hrem_ge : 2 ^ s ≤ m % 2 ^ i := by
        have hdiv1 : (m % 2 ^ i) / 2 ^ s % 2 = 1 := by
          have hfac : 2 ^ i = 2 ^ (i - s) * 2 ^ s := by rw [← Nat.pow_add]; congr 1; omega
          have hsplit : m = m % 2 ^ i + (m / 2 ^ i) * 2 ^ i := by
            have := Nat.div_add_mod m (2 ^ i); rw [Nat.mul_comm] at this; omega
          have hd1 : m / 2 ^ s = (m % 2 ^ i) / 2 ^ s + (m / 2 ^ i) * 2 ^ (i - s) := by
            conv => lhs; rw [hsplit]
            rw [hfac, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpos]
          have heven : 2 ∣ 2 ^ (i - s) := by
            cases hd : i - s with
            | zero => omega
            | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ d)
          rcases heven with ⟨r, hr⟩
          rw [Nat.testBit_eq_decide_div_mod_eq] at hbs
          have hm1 : m / 2 ^ s % 2 = 1 := of_decide_eq_true hbs
          rw [hd1, hr] at hm1
          have : (m / 2 ^ i) * (2 * r) = ((m / 2 ^ i) * r) * 2 := by ac_rfl
          rw [this] at hm1; omega
        rcases Nat.lt_or_ge (m % 2 ^ i) (2 ^ s) with hl | hg
        · rw [Nat.div_eq_of_lt hl] at hdiv1; omega
        · exact hg
      have hmod_lt : m % 2 ^ i < 2 ^ i := Nat.mod_lt _ hposi
      have hsplit : m - 2 ^ s = (m % 2 ^ i - 2 ^ s) + (m / 2 ^ i) * 2 ^ i := by
        have := Nat.div_add_mod m (2 ^ i); rw [Nat.mul_comm] at this; omega
      have hdiv_eq : (m - 2 ^ s) / 2 ^ i = m / 2 ^ i := by
        rw [hsplit, Nat.add_mul_div_right _ _ hposi, Nat.div_eq_of_lt (by omega), Nat.zero_add]
      rw [hdiv_eq]

private theorem sub_two_pow_eq_xor {m s : Nat} (hbs : m.testBit s = true) :
    m - 2 ^ s = m ^^^ (1 <<< s) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [sub_two_pow_testBit_eq hbs i, Nat.testBit_xor, Nat.testBit_shiftLeft]
  by_cases hi : i = s
  · subst hi; simp [hbs]
  · have hne : (decide (s ≤ i) && (1 : Nat).testBit (i - s)) = false := by
      by_cases hle : s ≤ i
      · simp only [hle, decide_true, Bool.true_and]
        cases hd : i - s with
        | zero => omega
        | succ d => simp [Nat.testBit_succ]
      · simp [hle]
    simp [hi, hne]

private theorem testBit_mobiusStage (n s tt mask : Nat) (_hs : s < n) (hm : mask < 2 ^ n) :
    (mobiusStage n s tt).testBit mask =
    if mask.testBit s then xor (tt.testBit mask) (tt.testBit (mask ^^^ (1 <<< s)))
    else tt.testBit mask := by
  simp only [mobiusStage, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_and]
  have hpow : 1 <<< s = 2 ^ s := by simp [Nat.shiftLeft_eq]
  rw [hpow]
  by_cases hbs : mask.testBit s
  · have hge : 2 ^ s ≤ mask := by
      rcases Nat.lt_or_ge mask (2 ^ s) with hlt | hge
      · exact absurd (testBit_false_of_lt hlt) (by rw [hbs]; decide)
      · exact hge
    have hsub_eq : mask - 2 ^ s = mask ^^^ (1 <<< s) := sub_two_pow_eq_xor hbs
    have hmask_sub : (mobiusMask n s).testBit (mask - 2 ^ s) = true := by
      rw [mobiusMask, testBit_natOfBitsPow2]
      have hpos : 0 < 2 ^ s := Nat.pow_pos (by omega)
      have hlt_sub : mask - 2 ^ s < 2 ^ n := by omega
      have hbit_sub : (mask - 2 ^ s).testBit s = false := by
        rw [sub_two_pow_testBit_eq hbs s]; simp
      simp [hlt_sub, hbit_sub]
    simp only [hbs, ↓reduceIte, hge, decide_true, Bool.true_and, hmask_sub, Bool.and_true]
    rw [hsub_eq, hpow]
  · simp only [hbs, Bool.false_eq_true, ↓reduceIte]
    by_cases hge : 2 ^ s ≤ mask
    · have hmask_sub : (mobiusMask n s).testBit (mask - 2 ^ s) = false := by
        rw [mobiusMask, testBit_natOfBitsPow2]
        have hbit_sub : (mask - 2 ^ s).testBit s = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, sub_div_self (Nat.pow_pos (by omega)) hge]
          rw [Nat.testBit_eq_decide_div_mod_eq] at hbs
          have hbf : decide (mask / 2 ^ s % 2 = 1) = false := Bool.eq_false_iff.mpr hbs
          have hm0 : mask / 2 ^ s % 2 = 0 := by
            have : ¬ (mask / 2 ^ s % 2 = 1) := of_decide_eq_false hbf; omega
          have h1 : 1 ≤ mask / 2 ^ s := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by omega)
          have : (mask / 2 ^ s - 1) % 2 = 1 := by omega
          simp [this]
        simp [hbit_sub]
      simp [hge, hmask_sub]
    · simp [hge]

private theorem mobiusLoop_sound (n k : Nat) (hk : k ≤ n) (tt : Nat) (mask : Nat) (hm : mask < 2 ^ n) :
    (mobiusLoop n k tt).testBit mask =
    xorPow2 0 k (fun sub =>
      if (sub &&& (mask % 2 ^ k)) == sub then tt.testBit (sub + (mask / 2 ^ k) * 2 ^ k) else false) := by
  induction k generalizing mask with
  | zero =>
    simp only [mobiusLoop, xorPow2, Nat.pow_zero, Nat.mod_one, Nat.div_one, Nat.mul_one, Nat.zero_add]
    simp
  | succ j ih =>
    simp only [mobiusLoop]
    rw [testBit_mobiusStage n j (mobiusLoop n j tt) mask (by omega) hm]
    have hpow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have hmod_split : mask % 2 ^ (j + 1) = mask % 2 ^ j + (if mask.testBit j then 2 ^ j else 0) := by
      have hdiv_mod : mask % 2 ^ (j + 1) = mask % 2 ^ j + (mask / 2 ^ j % 2) * 2 ^ j := by
        rw [Nat.pow_succ, Nat.mod_mul, Nat.mul_comm (2 ^ j)]
      rw [hdiv_mod, Nat.testBit_eq_decide_div_mod_eq]
      have : mask / 2 ^ j % 2 = 0 ∨ mask / 2 ^ j % 2 = 1 := by omega
      rcases this with h | h <;> simp [h]
    have hdiv_split : mask / 2 ^ j = (mask / 2 ^ (j + 1)) * 2 + (if mask.testBit j then 1 else 0) := by
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
      have : mask / 2 ^ j % 2 = 0 ∨ mask / 2 ^ j % 2 = 1 := by omega
      have hdm := Nat.div_add_mod (mask / 2 ^ j) 2
      rcases this with h | h <;> simp [h] <;> omega
    have hleft_congr : ∀ (b : Bool),
        xorPow2 0 j (fun sub =>
          if (sub &&& (mask % 2 ^ j + if b then 2 ^ j else 0)) == sub
          then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) =
        xorPow2 0 j (fun sub =>
          if (sub &&& (mask % 2 ^ j)) == sub
          then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) := by
      intro b
      suffices ∀ l r, l + 2 ^ r ≤ 2 ^ j →
          xorPow2 l r (fun sub => if (sub &&& (mask % 2 ^ j + if b then 2 ^ j else 0)) == sub
            then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) =
          xorPow2 l r (fun sub => if (sub &&& (mask % 2 ^ j)) == sub
            then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) from this 0 j (by omega)
      intro l r hr
      induction r generalizing l with
      | zero =>
        simp only [xorPow2]
        have hl : l < 2 ^ j := by simp at hr; omega
        have hand : l &&& (mask % 2 ^ j + if b then 2 ^ j else 0) = l &&& (mask % 2 ^ j) := by
          cases b
          · simp
          · apply Nat.eq_of_testBit_eq; intro t
            simp only [Nat.testBit_and]
            by_cases ht : t < j
            · have hbit_add : (mask % 2 ^ j + 2 ^ j).testBit t = (mask % 2 ^ j).testBit t := by
                rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
                have hfac : 2 ^ j = 2 ^ (j - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
                have hdiv : (mask % 2 ^ j + 2 ^ j) / 2 ^ t = (mask % 2 ^ j) / 2 ^ t + 2 ^ (j - t) := by
                  rw [hfac, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
                have heven : 2 ∣ 2 ^ (j - t) := by
                  cases hd : j - t with
                  | zero => omega
                  | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ d)
                rcases heven with ⟨q, hq⟩
                have : ((mask % 2 ^ j) / 2 ^ t + 2 * q) % 2 = (mask % 2 ^ j) / 2 ^ t % 2 := by omega
                rw [hdiv, hq, this]
              simp only [↓reduceIte, hbit_add]
            · have hl0 : l.testBit t = false :=
                testBit_false_of_lt (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by omega) (by omega)))
              simp [hl0]
        rw [hand]
      | succ d ihd =>
        have hpd : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
        have hposd : 0 < 2 ^ d := Nat.pow_pos (by omega)
        simp only [xorPow2, ihd l (by omega), ihd (l + 2 ^ d) (by omega)]
    change _ = xor (xorPow2 0 j _) (xorPow2 (0 + 2 ^ j) j _)
    rw [hmod_split]
    by_cases hbs : mask.testBit j
    · simp only [hbs, ↓reduceIte]
      have hge : 2 ^ j ≤ mask := by
        rcases Nat.lt_or_ge mask (2 ^ j) with hlt | hge
        · exact absurd (testBit_false_of_lt hlt) (by rw [hbs]; decide)
        · exact hge
      have hsub_xor : mask ^^^ (1 <<< j) = mask - 2 ^ j := (sub_two_pow_eq_xor hbs).symm
      have hmask_xor_lt : mask ^^^ (1 <<< j) < 2 ^ n := by rw [hsub_xor]; omega
      rw [ih (by omega) mask hm, ih (by omega) (mask ^^^ (1 <<< j)) hmask_xor_lt]
      have hx_mod : (mask ^^^ (1 <<< j)) % 2 ^ j = mask % 2 ^ j := by
        rw [hsub_xor]
        have := congrArg (· % 2 ^ j) (Nat.sub_add_cancel hge)
        rw [Nat.add_mod_right] at this; exact this
      have hx_div : (mask ^^^ (1 <<< j)) / 2 ^ j * 2 ^ j = mask / 2 ^ (j + 1) * 2 ^ (j + 1) := by
        rw [hsub_xor, sub_div_self hpos hge, hdiv_split]
        simp only [hbs, ↓reduceIte, Nat.add_sub_cancel, Nat.pow_succ]; ac_rfl
      have hm_div : mask / 2 ^ j * 2 ^ j = 2 ^ j + mask / 2 ^ (j + 1) * 2 ^ (j + 1) := by
        have h1 : mask / 2 ^ j = mask / 2 ^ (j + 1) * 2 + 1 := by rw [hdiv_split]; simp [hbs]
        have h2 : mask / 2 ^ (j + 1) * 2 * 2 ^ j = mask / 2 ^ (j + 1) * 2 ^ (j + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        rw [h1, Nat.add_mul, Nat.one_mul, h2, Nat.add_comm]
      have hleft_t : xorPow2 0 j (fun sub =>
          if (sub &&& (mask % 2 ^ j + 2 ^ j)) == sub
          then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) =
        xorPow2 0 j (fun sub =>
          if (sub &&& (mask % 2 ^ j)) == sub
          then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) := by
        simpa using hleft_congr true
      rw [hx_mod, hx_div, hm_div, hleft_t]
      have hright_shift :
          xorPow2 (0 + 2 ^ j) j (fun sub =>
            if (sub &&& (mask % 2 ^ j + 2 ^ j)) == sub
            then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) =
          xorPow2 0 j (fun sub =>
            if (sub &&& (mask % 2 ^ j)) == sub
            then tt.testBit (sub + (2 ^ j + mask / 2 ^ (j + 1) * 2 ^ (j + 1))) else false) := by
        suffices ∀ l r, l + 2 ^ r ≤ 2 ^ j →
            xorPow2 (l + 2 ^ j) r (fun sub =>
              if (sub &&& (mask % 2 ^ j + 2 ^ j)) == sub
              then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) =
            xorPow2 l r (fun sub =>
              if (sub &&& (mask % 2 ^ j)) == sub
              then tt.testBit (sub + (2 ^ j + mask / 2 ^ (j + 1) * 2 ^ (j + 1))) else false) from by
          simpa [Nat.zero_add] using this 0 j (by omega)
        intro l r hr
        induction r generalizing l with
        | zero =>
          simp only [xorPow2]
          have hl : l < 2 ^ j := by simp at hr; omega
          have hm_lt : mask % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
          have hand : ((l + 2 ^ j) &&& (mask % 2 ^ j + 2 ^ j) == l + 2 ^ j) =
              (l &&& (mask % 2 ^ j) == l) := by
            apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
            have hadd_bit : ∀ a t, a < 2 ^ j → (a + 2 ^ j).testBit t = (if t = j then true else a.testBit t) := by
              intro a t ha
              rw [Nat.testBit_eq_decide_div_mod_eq]
              by_cases ht : t = j
              · subst ht; rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt ha]; simp
              · rw [Nat.testBit_eq_decide_div_mod_eq]
                by_cases hlt : t < j
                · have hfac : 2 ^ j = 2 ^ (j - t) * 2 ^ t := by rw [← Nat.pow_add]; congr 1; omega
                  rw [hfac, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
                  have heven : 2 ∣ 2 ^ (j - t) := by
                    cases hd : j - t with
                    | zero => omega
                    | succ d => rw [Nat.pow_succ]; exact Nat.dvd_mul_left 2 (2 ^ d)
                  rcases heven with ⟨q, hq⟩
                  have : (a / 2 ^ t + 2 * q) % 2 = a / 2 ^ t % 2 := by omega
                  rw [hq, this]; simp [ht]
                · have hgt : j < t := by omega
                  have hlt_t : a + 2 ^ j < 2 ^ t := by
                    have h2 : 2 ^ (j + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
                    rw [Nat.pow_succ] at h2; omega
                  rw [Nat.div_eq_of_lt hlt_t, Nat.div_eq_of_lt (by omega)]; simp [ht]
            constructor
            · intro h; apply Nat.eq_of_testBit_eq; intro t
              have ht := congrArg (fun v => v.testBit t) h
              rw [Nat.testBit_and, hadd_bit l t hl, hadd_bit (mask % 2 ^ j) t hm_lt] at ht
              by_cases heq : t = j
              · subst heq; simp [testBit_false_of_lt hl]
              · simpa [heq] using ht
            · intro h; apply Nat.eq_of_testBit_eq; intro t
              rw [Nat.testBit_and, hadd_bit l t hl, hadd_bit (mask % 2 ^ j) t hm_lt]
              by_cases heq : t = j
              · simp [heq]
              · simp only [heq, ↓reduceIte]
                have ht := congrArg (fun v => v.testBit t) h
                simpa [Nat.testBit_and] using ht
          rw [hand]
          have harg : l + 2 ^ j + mask / 2 ^ (j + 1) * 2 ^ (j + 1) =
              l + (2 ^ j + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) := by omega
          rw [harg]
        | succ d ihd =>
          have hpd : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
          have hposd : 0 < 2 ^ d := Nat.pow_pos (by omega)
          simp only [xorPow2]
          have ha : l + 2 ^ j + 2 ^ d = (l + 2 ^ d) + 2 ^ j := by omega
          rw [ha, ihd l (by omega), ihd (l + 2 ^ d) (by omega)]
      rw [hright_shift]
      cases xorPow2 0 j (fun sub => if (sub &&& (mask % 2 ^ j)) == sub then tt.testBit (sub + (2 ^ j + mask / 2 ^ (j + 1) * 2 ^ (j + 1))) else false) <;>
      cases xorPow2 0 j (fun sub => if (sub &&& (mask % 2 ^ j)) == sub then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) <;> rfl
    · simp only [hbs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [ih (by omega) mask hm]
      have hm_div : mask / 2 ^ j * 2 ^ j = mask / 2 ^ (j + 1) * 2 ^ (j + 1) := by
        rw [hdiv_split]; simp only [hbs, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.pow_succ]; ac_rfl
      rw [hm_div]
      have hright_zero :
          xorPow2 (0 + 2 ^ j) j (fun sub =>
            if (sub &&& (mask % 2 ^ j)) == sub
            then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) = false := by
        suffices ∀ l r, 2 ^ j ≤ l →
            xorPow2 l r (fun sub =>
              if (sub &&& (mask % 2 ^ j)) == sub
              then tt.testBit (sub + mask / 2 ^ (j + 1) * 2 ^ (j + 1)) else false) = false from this (0 + 2 ^ j) j (by omega)
        intro l r hl
        induction r generalizing l with
        | zero =>
          simp only [xorPow2]
          have hne : (l &&& (mask % 2 ^ j) == l) = false := by
            apply beq_false_of_ne; intro h
            have hle : l &&& (mask % 2 ^ j) ≤ mask % 2 ^ j := Nat.and_le_right
            have hlt : mask % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
            omega
          simp [hne]
        | succ d ihd =>
          have hposd : 0 < 2 ^ d := Nat.pow_pos (by omega)
          simp only [xorPow2, ihd l hl, ihd (l + 2 ^ d) (by omega)]; rfl
      rw [hright_zero, Bool.xor_false]

/-- **Pure-Kernel Algebraic Degree Soundness Theorem** (works for any `n` in < 2 ms!). -/
theorem algDegree_of_mobius (n : Nat) (f : BitVec n → BitVec n)
    (slices : List (BitVec (2 ^ n))) (hs : slices = Circuit.funcToSlices n f)
    (d : Nat)
    (hchk : (List.range n).all (fun bit =>
      let anf := mobiusLoop n n (slices.getD bit 0).toNat
      allPow2 0 n (fun m => !(anf.testBit m) || decide (popcountNat n m ≤ d))) = true)
    (bitW : Nat) (hbitW : bitW < n) (maskW : BitVec n)
    (hw_anf : (mobiusLoop n n (slices.getD bitW 0).toNat).testBit maskW.toNat = true)
    (hw_deg : popcountNat n maskW.toNat = d) :
    AlgDegree f d := by
  have hanf_eq : ∀ bit, bit < n → ∀ mask : BitVec n,
      (mobiusLoop n n (slices.getD bit 0).toNat).testBit mask.toNat = anfCoeff f bit mask := by
    intro bit hbit mask
    rw [mobiusLoop_sound n n (Nat.le_refl n) _ mask.toNat mask.isLt]
    simp only [anfCoeff, Nat.mod_eq_of_lt mask.isLt, Nat.div_eq_of_lt mask.isLt, Nat.zero_mul, Nat.add_zero]
    suffices ∀ l r, l + 2 ^ r ≤ 2 ^ n →
        xorPow2 l r (fun sub => if (sub &&& mask.toNat) == sub then (slices.getD bit 0).toNat.testBit sub else false) =
        xorPow2 l r (fun k => let x := BitVec.ofNat n k; if (x &&& mask) == x then (f x).getLsbD bit else false) from
      this 0 n (by omega)
    intro l r hr
    induction r generalizing l with
    | zero =>
      simp only [xorPow2]
      have hl : l < 2 ^ n := by simp at hr; omega
      have hcond : ((l &&& mask.toNat) == l) = ((BitVec.ofNat n l &&& mask) == BitVec.ofNat n l) := by
        apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
        constructor
        · intro h; apply BitVec.eq_of_toNat_eq; simpa [BitVec.toNat_and, Nat.mod_eq_of_lt hl] using h
        · intro h; have := congrArg BitVec.toNat h; simpa [BitVec.toNat_and, Nat.mod_eq_of_lt hl] using this
      have hval : (slices.getD bit 0).toNat.testBit l = (f (BitVec.ofNat n l)).getLsbD bit := by
        rw [hs, Circuit.funcToSlices]
        have hget : ((List.range n).map (fun j =>
            bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD j))).getD bit 0 =
            bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD bit) := by
          simp [List.getD, hbit]
        rw [hget]
        change (bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD bit)).getLsbD l = _
        rw [getLsbD_bvOfFnPow2]; simp [hl]
      rw [hcond, hval]
    | succ s ihs =>
      have hps : 2 ^ (s + 1) = 2 ^ s + 2 ^ s := by rw [Nat.pow_succ]; omega
      have hposs : 0 < 2 ^ s := Nat.pow_pos (by omega)
      simp only [xorPow2, ihs l (by omega), ihs (l + 2 ^ s) (by omega)]
  constructor
  · intro bit hbit mask htrue
    rw [← hanf_eq bit hbit mask] at htrue
    have hmem : bit ∈ List.range n := List.mem_range.mpr hbit
    have hall := List.all_eq_true.mp hchk bit hmem
    have hm := allPow2_sound 0 n _ hall mask.toNat (Nat.zero_le _) (by simpa using mask.isLt)
    simp only [htrue, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hm
    exact hm
  · refine ⟨bitW, hbitW, maskW, ?_, hw_deg⟩
    rw [← hanf_eq bitW hbitW maskW]; exact hw_anf

/-! ### Certified Cryptographic Properties of `aesInv`, `aesSbox`, `sm4Sbox`, `fidesDillon` -/

theorem aesInv_involutory : Involutory aesInv := aesInv_aesInv

theorem aesInv_bijective : Bijective aesInv := bijective_of_involutory aesInv aesInv_involutory

theorem aesInv_diffUniform_4 : DiffUniform aesInv 4 := by
  have hsym : ∀ dx : BitVec 8, dx ≠ 0#8 → ∀ dy : BitVec 8,
      ddtCount aesInv dx dy = ddtCount aesInv 1#8 (aesMul dx dy) := by
    intro dx hdx dy
    unfold ddtCount
    let φ : BitVec 8 → BitVec 8 := fun u => aesMul dx u
    let φInv : BitVec 8 → BitVec 8 := fun x => aesMul (aesInv dx) x
    have hφ : Bijective φ := bijective_of_inv φ φInv
      (fun u => by simp only [φ, φInv, ← aesMul_assoc, aesMul_comm (aesInv dx) dx, aesMul_aesInv dx hdx, aesMul_one_left])
      (fun x => by simp only [φ, φInv, ← aesMul_assoc, aesMul_aesInv dx hdx, aesMul_one_left])
    rw [← countBV_bijective φ hφ]
    apply countBV_congr
    intro u
    have h1 : aesInv (aesMul dx u) ^^^ aesInv (aesMul dx u ^^^ dx) =
        aesMul (aesInv dx) (aesInv u ^^^ aesInv (u ^^^ 1#8)) := by
      have harg : aesMul dx u ^^^ dx = aesMul dx (u ^^^ 1#8) := by
        change gf256Mul 0x11b dx u ^^^ dx = gf256Mul 0x11b dx (u ^^^ 1#8)
        rw [gf256Mul_xor_right]; symm; congr 1; exact aesMul_one_right dx
      rw [harg, aesInv_mul, aesInv_mul, ← gf256Mul_xor_right]
    simp only [φ, h1]
    apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]
    constructor
    · intro h
      have h2 := congrArg (aesMul dx) h
      rw [← aesMul_assoc, aesMul_aesInv dx hdx, aesMul_one_left] at h2
      exact h2
    · intro h
      have h2 := congrArg (aesMul (aesInv dx)) h
      rw [← aesMul_assoc, aesMul_comm (aesInv dx) dx, aesMul_aesInv dx hdx, aesMul_one_left] at h2
      exact h2
  have hdx1 : ∀ dy : BitVec 8, ddtCount aesInv 1#8 dy ≤ 4 := by
    have hchk : (((512 + 4) * onesMask10_256 - ddtPackLoop 8 aesInv 1#8 0 8) &&& signMask10_256) = signMask10_256 := rfl
    rw [ddtPackLoop_eq_packLanes10, onesMask10_256_eq, signMask10_256_eq] at hchk
    intro dy
    have hres := swar_hi_bound_sound 8 4 (fun k => ddtCount aesInv 1#8 (BitVec.ofNat 8 k))
      (by decide) (fun k _ => countBV_le 8 _) hchk dy.toNat dy.isLt
    simpa using hres
  refine ⟨fun dx hdx dy => by rw [hsym dx hdx dy]; exact hdx1 _, ⟨1#8, by decide, 1#8, rfl⟩⟩

def aesDualCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x01#8 | ⟨1, _⟩ => 0x8c#8 | ⟨2, _⟩ => 0x46#8 | ⟨3, _⟩ => 0x22#8
  | ⟨4, _⟩ => 0x10#8 | ⟨5, _⟩ => 0x08#8 | ⟨6, _⟩ => 0x04#8 | ⟨7, _⟩ => 0x02#8

def aesDualInvCols : Fin 8 → BitVec 8
  | ⟨0, _⟩ => 0x01#8 | ⟨1, _⟩ => 0x80#8 | ⟨2, _⟩ => 0x40#8 | ⟨3, _⟩ => 0x20#8
  | ⟨4, _⟩ => 0x10#8 | ⟨5, _⟩ => 0x88#8 | ⟨6, _⟩ => 0xc4#8 | ⟨7, _⟩ => 0x62#8

def aesDualIso : LinIso 8 := mkLinIso8 aesDualCols aesDualInvCols rfl rfl

private theorem dotParity_eq_aesMul_lsb0 (b y : BitVec 8) :
    dotParity b y = (aesMul (aesDualIso.fn b) y).getLsbD 0 := by
  have hbasis : ∀ i j, i < 8 → j < 8 →
      dotParity (basis8 i) (basis8 j) = (aesMul (aesDualIso.fn (basis8 i)) (basis8 j)).getLsbD 0 := by
    have hall : allPow2 0 3 (fun ii => allPow2 0 3 (fun jj =>
        dotParity (basis8 ii) (basis8 jj) == (aesMul (aesDualIso.fn (basis8 ii)) (basis8 jj)).getLsbD 0)) = true := rfl
    intro i j hi hj
    exact beq_iff_eq.mp (all8_sound _ (all8_sound _ hall i hi) j hj)
  have hzero_l : ∀ v, dotParity 0#8 v = false := fun v => by simp [dotParity, popcountNat]
  have hzero_r : ∀ v, dotParity v 0#8 = false := fun v => by simp [dotParity, popcountNat]
  have hstep1 : ∀ i, i < 8 → dotParity (basis8 i) y = (aesMul (aesDualIso.fn (basis8 i)) y).getLsbD 0 := by
    intro i hi
    have hterm : ∀ j, j < 8 → ∀ flag : Bool,
        dotParity (basis8 i) (if flag then basis8 j else 0#8) =
        (aesMul (aesDualIso.fn (basis8 i)) (if flag then basis8 j else 0#8)).getLsbD 0 := by
      intro j hj flag; cases flag
      · simp only [Bool.false_eq_true, ↓reduceIte, hzero_r, aesMul_zero_right]; rfl
      · exact hbasis i j hi hj
    rw [bv8_basis_decomp y]
    simp only [dotParity_xor_right, gf256Mul_xor_right, BitVec.getLsbD_xor]
    simp only [hterm 0 (by omega), hterm 1 (by omega), hterm 2 (by omega), hterm 3 (by omega),
      hterm 4 (by omega), hterm 5 (by omega), hterm 6 (by omega), hterm 7 (by omega)]
  have hterm2 : ∀ i, i < 8 → ∀ flag : Bool,
      dotParity (if flag then basis8 i else 0#8) y =
      (aesMul (aesDualIso.fn (if flag then basis8 i else 0#8)) y).getLsbD 0 := by
    intro i hi flag; cases flag
    · simp only [Bool.false_eq_true, ↓reduceIte, hzero_l]
      rw [aesDualIso.map_zero, aesMul_zero_left]; rfl
    · exact hstep1 i hi
  rw [bv8_basis_decomp b]
  simp only [dotParity_xor_left, aesDualIso.xor_eq, gf256Mul_xor_left, BitVec.getLsbD_xor]
  simp only [hterm2 0 (by omega), hterm2 1 (by omega), hterm2 2 (by omega), hterm2 3 (by omega),
    hterm2 4 (by omega), hterm2 5 (by omega), hterm2 6 (by omega), hterm2 7 (by omega)]

/-- Concrete 256-bit truth table of `(aesInv x)[0]` (verified by `rfl` below!). -/
def aesInvBit0Lit : Nat :=
  0x55439ccb9a3a178d99bc205954085d25502ffe9cd0c5edfdfa3209b816b8e6d6

private theorem aesInvBit0Lit_ok :
    allBV 8 (fun v => (((aesInvBit0Lit >>> v.toNat) &&& 1 == 1) == dotParity 1#8 (aesInv v))) = true := rfl

private theorem aesInv_walsh_hi :
    (((512 + 144) * onesMask10_256 - walshSum8 aesInvBit0Lit 0 8) &&& signMask10_256) = signMask10_256 := rfl

private theorem aesInv_walsh_lo :
    ((walshSum8 aesInvBit0Lit 0 8 + (512 - 112) * onesMask10_256) &&& signMask10_256) = signMask10_256 := rfl

private theorem aesInv_walsh_witness : (walshCoeff aesInv 99#8 1#8).natAbs = 32 := rfl

theorem aesInv_nonlinearity_112 : Nonlinearity aesInv 112 := by
  have hsym : ∀ a b : BitVec 8, b ≠ 0#8 →
      walshCoeff aesInv a b = walshCoeff aesInv (aesDualIso.inv (aesMul (aesDualIso.fn a) (aesDualIso.fn b))) 1#8 := by
    intro a b hb
    let d := aesDualIso.fn b
    have hd : d ≠ 0#8 := fun h0 => hb ((aesDualIso.eq_zero_iff b).mp h0)
    simp only [walshCoeff, walshDisagreeCount]
    apply congrArg (fun c : Nat => (2 ^ 8 : Int) - 2 * (c : Int))
    let φ : BitVec 8 → BitVec 8 := fun u => aesMul d u
    let φInv : BitVec 8 → BitVec 8 := fun x => aesMul (aesInv d) x
    have hφ : Bijective φ := bijective_of_inv φ φInv
      (fun u => by simp only [φ, φInv, ← aesMul_assoc, aesMul_comm (aesInv d) d, aesMul_aesInv d hd, aesMul_one_left])
      (fun x => by simp only [φ, φInv, ← aesMul_assoc, aesMul_aesInv d hd, aesMul_one_left])
    rw [← countBV_bijective φ hφ]
    apply countBV_congr
    intro u
    have h1 : dotParity a (φ u) = dotParity (aesDualIso.inv (aesMul (aesDualIso.fn a) d)) u := by
      rw [dotParity_eq_aesMul_lsb0, dotParity_eq_aesMul_lsb0, aesDualIso.right_inv, aesMul_assoc]
    have h2 : dotParity b (aesInv (φ u)) = dotParity 1#8 (aesInv u) := by
      rw [dotParity_eq_aesMul_lsb0, dotParity_eq_aesMul_lsb0]
      change (aesMul d (aesInv (aesMul d u))).getLsbD 0 = (aesMul (aesDualIso.fn 1#8) (aesInv u)).getLsbD 0
      have hd1 : aesDualIso.fn 1#8 = 1#8 := rfl
      rw [hd1, aesInv_mul, ← aesMul_assoc, aesMul_aesInv d hd, aesMul_one_left]
    rw [h1, h2]
  have hb1 : ∀ a : BitVec 8, (walshCoeff aesInv a 1#8).natAbs ≤ 32 := by
    have htt1 : ∀ x : BitVec 8, ((aesInvBit0Lit >>> x.toNat) &&& 1 == 1) = dotParity 1#8 (aesInv x) :=
      fun x => beq_iff_eq.mp (allBV_sound 8 _ aesInvBit0Lit_ok x)
    have hpack : walshSum8 aesInvBit0Lit 0 8 =
        packLanes10 0 8 (fun k => walshDisagreeCount aesInv (BitVec.ofNat 8 k) 1#8) :=
      walshSum8_eq_pack aesInv 1#8 aesInvBit0Lit htt1 0 8 (by decide)
    have hhi_chk : (((512 + 144) * packLanes10 0 8 (fun _ => 1) -
        packLanes10 0 8 (fun k => walshDisagreeCount aesInv (BitVec.ofNat 8 k) 1#8)) &&&
        (512 * packLanes10 0 8 (fun _ => 1))) = 512 * packLanes10 0 8 (fun _ => 1) := by
      rw [← hpack, ← signMask10_256_eq, ← onesMask10_256_eq]; exact aesInv_walsh_hi
    have hlo_chk : ((packLanes10 0 8 (fun k => walshDisagreeCount aesInv (BitVec.ofNat 8 k) 1#8) +
        (512 - 112) * packLanes10 0 8 (fun _ => 1)) &&&
        (512 * packLanes10 0 8 (fun _ => 1))) = 512 * packLanes10 0 8 (fun _ => 1) := by
      rw [← hpack, ← signMask10_256_eq, ← onesMask10_256_eq]; exact aesInv_walsh_lo
    intro a
    have hhi := swar_hi_bound_sound 8 144 (fun k => walshDisagreeCount aesInv (BitVec.ofNat 8 k) 1#8)
      (by decide) (fun k _ => countBV_le 8 _) hhi_chk a.toNat a.isLt
    have hlo := swar_lo_bound_sound 8 112 (fun k => walshDisagreeCount aesInv (BitVec.ofNat 8 k) 1#8)
      (by decide) (fun k _ => countBV_le 8 _) hlo_chk a.toNat a.isLt
    have hof : BitVec.ofNat 8 a.toNat = a := BitVec.eq_of_toNat_eq (by simp)
    rw [hof] at hhi hlo
    simp only [walshCoeff]
    omega
  refine ⟨fun a b hb => by rw [hsym a b hb]; exact hb1 _, ⟨99#8, 1#8, by decide, aesInv_walsh_witness⟩⟩

def idLinIso8 : LinIso 8 where
  fn := id
  inv := id
  xor_eq := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def aesLinIso : LinIso 8 where
  fn := aesLin
  inv := aesLinInv
  xor_eq := aesLin_xor
  left_inv := aesLin_inv_left
  right_inv := aesLin_inv_right

theorem aesSbox_bijective : Bijective aesSbox :=
  affine_equiv_bijective aesInv aesSbox idLinIso8 aesLinIso 0#8 0x63#8
    (fun x => by simp [aesSbox, idLinIso8, aesLinIso]) aesInv_bijective

theorem aesSbox_diffUniform_4 : DiffUniform aesSbox 4 :=
  affine_equiv_diffUniform aesInv aesSbox idLinIso8 aesLinIso 0#8 0x63#8 4
    (fun x => by simp [aesSbox, idLinIso8, aesLinIso]) aesInv_diffUniform_4

theorem aesSbox_nonlinearity_112 : Nonlinearity aesSbox 112 :=
  affine_equiv_nonlinearity8 aesInv aesSbox idLinIso8 aesLinIso 0#8 0x63#8 112
    (fun x => by simp [aesSbox, idLinIso8, aesLinIso]) aesInv_nonlinearity_112

theorem aesSbox_algDegree_7 : AlgDegree aesSbox 7 :=
  algDegree_of_mobius 8 aesSbox aesSboxSlices rfl 7 rfl 0 (by decide) 223#8 rfl rfl

def sm4InIso : LinIso 8 := mkLinIso8 sm4ToAesInCols sm4ToAesInInvCols rfl rfl
def sm4OutIso : LinIso 8 := mkLinIso8 sm4ToAesOutCols sm4ToAesOutInvCols rfl rfl

theorem sm4Sbox_bijective : Bijective sm4Sbox :=
  affine_equiv_bijective aesInv sm4Sbox sm4InIso sm4OutIso 0x3e#8 0xd3#8
    sm4Sbox_affine_equiv_aesInv aesInv_bijective

theorem sm4Sbox_diffUniform_4 : DiffUniform sm4Sbox 4 :=
  affine_equiv_diffUniform aesInv sm4Sbox sm4InIso sm4OutIso 0x3e#8 0xd3#8 4
    sm4Sbox_affine_equiv_aesInv aesInv_diffUniform_4

theorem sm4Sbox_nonlinearity_112 : Nonlinearity sm4Sbox 112 :=
  affine_equiv_nonlinearity8 aesInv sm4Sbox sm4InIso sm4OutIso 0x3e#8 0xd3#8 112
    sm4Sbox_affine_equiv_aesInv aesInv_nonlinearity_112

theorem sm4Sbox_algDegree_7 : AlgDegree sm4Sbox 7 :=
  algDegree_of_mobius 8 sm4Sbox sm4SboxSlices rfl 7 rfl 0 (by decide) 127#8 rfl rfl

/-- Helper to pack a 6-bit S-box into a 512-bit byte-addressed table. -/
def packTable6 (f : BitVec 6 → BitVec 6) (lo : Nat) : Nat → Nat
  | 0     => (f (BitVec.ofNat 6 lo)).toNat <<< (8 * lo)
  | k + 1 => packTable6 f lo k ||| packTable6 f (lo + 2 ^ k) k

def dillon2010InvArray : Array (BitVec 6) := #[
   0#6, 38#6, 18#6, 12#6, 50#6, 54#6, 57#6, 44#6,
  21#6, 56#6, 20#6, 49#6, 61#6,  3#6, 27#6,  4#6,
  36#6, 35#6,  5#6, 25#6, 13#6, 34#6, 63#6, 58#6,
  31#6,  8#6, 29#6, 33#6, 51#6, 37#6, 60#6, 48#6,
  59#6, 15#6, 19#6,  7#6, 17#6, 23#6, 47#6, 32#6,
  41#6, 14#6, 26#6, 45#6, 46#6, 10#6, 53#6, 40#6,
   2#6, 55#6, 28#6, 42#6, 11#6,  6#6,  1#6, 62#6,
  43#6, 22#6, 30#6, 16#6, 24#6, 52#6, 39#6,  9#6
]

def dillon2010Inv (x : BitVec 6) : BitVec 6 :=
  dillon2010InvArray.getD x.toNat 0#6

theorem dillon2010_bijective : Bijective dillon2010Table :=
  bijective_of_inv dillon2010Table dillon2010Inv
    (fun x => beq_iff_eq.mp (allBV_sound 6 (fun v => dillon2010Inv (dillon2010Table v) == v) rfl x))
    (fun y => beq_iff_eq.mp (allBV_sound 6 (fun v => dillon2010Table (dillon2010Inv v) == v) rfl y))

def dillon2010Packed : Nat := packTable6 dillon2010Table 0 6

theorem dillon2010_diffUniform_2 : DiffUniform dillon2010Table 2 :=
  diffUniform_of_ddtPack6 dillon2010Table dillon2010Packed 2 (by decide) rfl rfl 1#6 54#6 (by decide) rfl

theorem dillon2010_nonlinearity_24 : Nonlinearity dillon2010Table 24 :=
  nonlinearity_of_walsh6 dillon2010Table dillon2010Slices rfl 24 (by decide) rfl 1#6 1#6 (by decide) rfl

theorem dillon2010_algDegree_4 : AlgDegree dillon2010Table 4 :=
  algDegree_of_mobius 6 dillon2010Table dillon2010Slices rfl 4 rfl 0 (by decide) 23#6 rfl rfl

def fides2013InvArray : Array (BitVec 6) := #[
   1#6, 55#6, 23#6, 12#6, 39#6, 34#6, 45#6, 60#6,
  16#6, 44#6, 17#6, 37#6, 40#6,  3#6, 30#6,  4#6,
  52#6, 51#6,  5#6, 29#6, 13#6, 50#6, 43#6, 47#6,
  27#6,  9#6, 24#6, 48#6, 38#6, 53#6, 41#6, 36#6,
  46#6, 14#6, 22#6,  6#6, 21#6, 19#6, 62#6, 49#6,
  56#6, 15#6, 31#6, 61#6, 63#6, 10#6, 32#6, 57#6,
   2#6, 35#6, 25#6, 58#6, 11#6,  7#6,  0#6, 42#6,
  59#6, 18#6, 26#6, 20#6, 28#6, 33#6, 54#6,  8#6
]

def fides2013Inv (x : BitVec 6) : BitVec 6 :=
  fides2013InvArray.getD x.toNat 0#6

theorem fides2013_bijective : Bijective fides2013Table :=
  bijective_of_inv fides2013Table fides2013Inv
    (fun x => beq_iff_eq.mp (allBV_sound 6 (fun v => fides2013Inv (fides2013Table v) == v) rfl x))
    (fun y => beq_iff_eq.mp (allBV_sound 6 (fun v => fides2013Table (fides2013Inv v) == v) rfl y))

def fides2013Packed : Nat := packTable6 fides2013Table 0 6

theorem fides2013_diffUniform_2 : DiffUniform fides2013Table 2 :=
  diffUniform_of_ddtPack6 fides2013Table fides2013Packed 2 (by decide) rfl rfl 1#6 54#6 (by decide) rfl

theorem fides2013_nonlinearity_24 : Nonlinearity fides2013Table 24 :=
  nonlinearity_of_walsh6 fides2013Table fides2013Slices rfl 24 (by decide) rfl 6#6 1#6 (by decide) rfl

theorem fides2013_algDegree_4 : AlgDegree fides2013Table 4 :=
  algDegree_of_mobius 6 fides2013Table fides2013Slices rfl 4 rfl 0 (by decide) 23#6 rfl rfl

/-- **Pure-Kernel Certification of Exact FIDES (Bilgin et al., CHES 2013) 6-Bit APN S-Box**:
    `Bijective`, `DiffUniform 2` (APN), `Nonlinearity 24`, and `AlgDegree 4`. -/
theorem fides2013_is_apn :
    Bijective fides2013Table ∧
    DiffUniform fides2013Table 2 ∧
    Nonlinearity fides2013Table 24 ∧
    AlgDegree fides2013Table 4 :=
  ⟨fides2013_bijective, fides2013_diffUniform_2, fides2013_nonlinearity_24, fides2013_algDegree_4⟩

end SboxAES108
