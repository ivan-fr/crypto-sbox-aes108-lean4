/-!
# Boolean Combinational Circuits over `{AND, XOR, XNOR, NOT}`

Pure-kernel Lean 4.37.0 definitions of topological Boolean DAGs, exact gate-count
and depth metrics (`totalGates`, `countAnd`, `countXor`, `countXnor`, `countNot`,
`andDepth`, `logicDepth`), single-input semantics `evalBitVec`, and bit-sliced
parallel evaluation `evalSlice` with a full structural soundness proof
(`evalSlice_sound`) requiring zero `native_decide` and zero extra axioms.
-/

namespace SboxAES108

/-- Build a natural number whose lower `m` bits are `f 0, f 1, ..., f (m - 1)`. -/
def natOfBits : Nat → (Nat → Bool) → Nat
  | 0, _     => 0
  | k + 1, f => natOfBits k f ||| (if f k then 1 <<< k else 0)

/-- Build a `BitVec m` whose `i`-th bit (for `i < m`) is `f i`. -/
def bvOfFn (m : Nat) (f : Nat → Bool) : BitVec m :=
  BitVec.ofNat m (natOfBits m f)

theorem testBit_natOfBits (m : Nat) (f : Nat → Bool) (i : Nat) :
    (natOfBits m f).testBit i = (decide (i < m) && f i) := by
  induction m with
  | zero => simp [natOfBits]
  | succ k ih =>
    simp only [natOfBits, Nat.testBit_or, ih]
    by_cases hlt : i < k
    · have hne : i ≠ k := Nat.ne_of_lt hlt
      have hlt' : i < k + 1 := Nat.lt_succ_of_lt hlt
      have hbit : (if f k then 1 <<< k else 0).testBit i = false := by
        split
        · simp [Nat.testBit_shiftLeft, Nat.not_le.mpr hlt]
        · simp
      simp [hlt, hlt', hbit]
    · by_cases heq : i = k
      · subst heq
        have hbit : (if f i then 1 <<< i else 0).testBit i = f i := by
          cases hfk : f i <;> simp [Nat.testBit_shiftLeft]
        simp [hbit]
      · have hgt : ¬ i < k + 1 := by omega
        have hgt_k : k < i := by omega
        have hbit : (if f k then 1 <<< k else 0).testBit i = false := by
          split
          · simp only [Nat.testBit_shiftLeft, Nat.le_of_lt hgt_k, decide_true, Bool.true_and]
            have hne0 : i - k ≠ 0 := by omega
            cases hsub : i - k with
            | zero => exact absurd hsub hne0
            | succ d => simp [Nat.testBit_succ]
          · simp
        simp [hlt, hgt, hbit]

theorem getLsbD_bvOfFn (m : Nat) (f : Nat → Bool) (i : Nat) :
    (bvOfFn m f).getLsbD i = (decide (i < m) && f i) := by
  simp only [bvOfFn, BitVec.getLsbD_ofNat, testBit_natOfBits]
  by_cases hi : i < m <;> simp [hi]

/-- Balanced binary-tree bit builder over `[lo, lo + 2^k)` (recursion depth `k`, never hits `maxRecDepth`). -/
def natOfBitsPow2 (lo : Nat) : Nat → (Nat → Bool) → Nat
  | 0, f     => if f lo then 1 <<< lo else 0
  | k + 1, f => natOfBitsPow2 lo k f ||| natOfBitsPow2 (lo + 2 ^ k) k f

def bvOfFnPow2 (k : Nat) (f : Nat → Bool) : BitVec (2 ^ k) :=
  BitVec.ofNat (2 ^ k) (natOfBitsPow2 0 k f)

theorem testBit_natOfBitsPow2 (lo k : Nat) (f : Nat → Bool) (i : Nat) :
    (natOfBitsPow2 lo k f).testBit i = (decide (lo ≤ i ∧ i < lo + 2 ^ k) && f i) := by
  induction k generalizing lo with
  | zero =>
    simp only [natOfBitsPow2, Nat.pow_zero]
    by_cases h : i = lo
    · subst h
      cases hfi : f i <;> simp [Nat.testBit_shiftLeft]
    · have hcond : ¬ (lo ≤ i ∧ i < lo + 1) := by omega
      have hbit : (if f lo then 1 <<< lo else 0).testBit i = false := by
        split
        · simp only [Nat.testBit_shiftLeft]
          by_cases hle : lo ≤ i
          · simp only [hle, decide_true, Bool.true_and]
            have hne : i - lo ≠ 0 := by omega
            cases hd : i - lo with
            | zero => exact absurd hd hne
            | succ d => simp [Nat.testBit_succ]
          · simp [hle]
        · simp
      simp [hcond, hbit]
  | succ m ih =>
    simp only [natOfBitsPow2, Nat.testBit_or, ih]
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
    by_cases h1 : lo ≤ i ∧ i < lo + 2 ^ m
    · have h2 : ¬ (lo + 2 ^ m ≤ i ∧ i < lo + 2 ^ m + 2 ^ m) := by omega
      have h3 : lo ≤ i ∧ i < lo + 2 ^ (m + 1) := by omega
      simp [h1, h2, h3]
    · by_cases h2 : lo + 2 ^ m ≤ i ∧ i < lo + 2 ^ m + 2 ^ m
      · have h3 : lo ≤ i ∧ i < lo + 2 ^ (m + 1) := by omega
        simp [h2, h3]
      · have h3 : ¬ (lo ≤ i ∧ i < lo + 2 ^ (m + 1)) := by omega
        simp [h1, h2, h3]

theorem getLsbD_bvOfFnPow2 (k : Nat) (f : Nat → Bool) (i : Nat) :
    (bvOfFnPow2 k f).getLsbD i = (decide (i < 2 ^ k) && f i) := by
  simp only [bvOfFnPow2, BitVec.getLsbD_ofNat, testBit_natOfBitsPow2]
  by_cases hi : i < 2 ^ k <;> simp [hi]

/-- Allowed combinational gates in the `{AND, XOR, XNOR, NOT}` basis. -/
inductive GateOp where
  | and  : GateOp
  | xor  : GateOp
  | xnor : GateOp
  | not  : GateOp
  deriving DecidableEq, Repr, BEq

/-- A single gate in a topologically ordered combinational DAG.
    For unary `not`, `b` is ignored (set to `0`). -/
structure Gate where
  op : GateOp
  a  : Nat
  b  : Nat := 0
  deriving DecidableEq, Repr, BEq

/-- A combinational circuit with `nIn` inputs, `nOut` outputs, a list of gates
    at wire indices `nIn, nIn + 1, ..., nIn + gates.length - 1`, and output wire
    indices `outputs` (LSB first). -/
structure Circuit where
  nIn     : Nat
  nOut    : Nat
  gates   : List Gate
  outputs : List Nat
  deriving DecidableEq, Repr

namespace Circuit

/-- Strict topological DAG well-formedness: every gate references strictly earlier
    wires, `outputs.length = nOut`, and every output wire is in bounds. -/
def wfGates (w : Nat) : List Gate → Bool
  | [] => true
  | g :: gs =>
    let ok := match g.op with
      | .not => g.a < w
      | _    => g.a < w && g.b < w
    ok && wfGates (w + 1) gs

def wf (c : Circuit) : Bool :=
  c.outputs.length == c.nOut &&
  wfGates c.nIn c.gates &&
  c.outputs.all (fun w => w < c.nIn + c.gates.length)

/-- Exact gate counters. -/
def totalGates (c : Circuit) : Nat := c.gates.length
def countAnd   (c : Circuit) : Nat := (c.gates.filter (·.op == .and)).length
def countXor   (c : Circuit) : Nat := (c.gates.filter (·.op == .xor)).length
def countXnor  (c : Circuit) : Nat := (c.gates.filter (·.op == .xnor)).length
def countNot   (c : Circuit) : Nat := (c.gates.filter (·.op == .not)).length

/-- Per-wire AND-depth and logic-depth tables (inputs have depth `0`). -/
def depthStep (isAndDepth : Bool) (depths : Array Nat) (g : Gate) : Array Nat :=
  let da := depths.getD g.a 0
  let db := depths.getD g.b 0
  let d := match g.op with
    | .and  => max da db + 1
    | .xor  => if isAndDepth then max da db else max da db + 1
    | .xnor => if isAndDepth then max da db else max da db + 1
    | .not  => if isAndDepth then da else da + 1
  depths.push d

def wireAndDepths (c : Circuit) : Array Nat :=
  c.gates.foldl (depthStep true) (Array.replicate c.nIn 0)

def wireLogicDepths (c : Circuit) : Array Nat :=
  c.gates.foldl (depthStep false) (Array.replicate c.nIn 0)

def andDepth (c : Circuit) : Nat :=
  let ds := c.wireAndDepths
  c.outputs.foldl (fun acc w => max acc (ds.getD w 0)) 0

def logicDepth (c : Circuit) : Nat :=
  let ds := c.wireLogicDepths
  c.outputs.foldl (fun acc w => max acc (ds.getD w 0)) 0

/-! ### Exact Single-Input Boolean Semantics -/

/-- Evaluate one gate on a Boolean wire table (stored as a `List Bool`). -/
def evalGateBool (wires : List Bool) (g : Gate) : Bool :=
  let va := wires.getD g.a false
  let vb := wires.getD g.b false
  match g.op with
  | .and  => va && vb
  | .xor  => xor va vb
  | .xnor => !(xor va vb)
  | .not  => !va

/-- Initial wire values for input `x : BitVec n`. -/
def initWiresBool (n : Nat) (x : BitVec n) : List Bool :=
  (List.range n).map (fun i => x.getLsbD i)

/-- Evaluate all gates sequentially starting from initial wire list. -/
def evalGatesBool (wires : List Bool) : List Gate → List Bool
  | [] => wires
  | g :: gs => evalGatesBool (wires ++ [evalGateBool wires g]) gs

/-- Pack a list of output bits (LSB first) into a `BitVec n`. -/
def packBits (n : Nat) (bits : List Bool) : BitVec n :=
  bvOfFn n (fun i => bits.getD i false)

/-- Exact single-input evaluation `c.evalBitVec n x : BitVec n`. -/
def evalBitVec (c : Circuit) (n : Nat) (x : BitVec n) : BitVec n :=
  let wires := evalGatesBool (initWiresBool n x) c.gates
  packBits n (c.outputs.map (fun w => wires.getD w false))

/-! ### Bit-Sliced Parallel Kernel Semantics on `BitVec (2^n)` -/

/-- Truth-table slice for input bit `i` over all `2^n` inputs `0 .. 2^n - 1`. -/
def inputSlice (n i : Nat) : BitVec (2 ^ n) :=
  bvOfFnPow2 n (fun k => k.testBit i)

/-- Evaluate one gate on bit-sliced truth tables (`BitVec (2^n)` per wire). -/
def evalGateSlice (n : Nat) (wires : List (BitVec (2 ^ n))) (g : Gate) : BitVec (2 ^ n) :=
  let va := wires.getD g.a 0
  let vb := wires.getD g.b 0
  match g.op with
  | .and  => va &&& vb
  | .xor  => va ^^^ vb
  | .xnor => ~~~(va ^^^ vb)
  | .not  => ~~~va

def initWiresSlice (n : Nat) : List (BitVec (2 ^ n)) :=
  (List.range n).map (inputSlice n)

def evalGatesSlice (n : Nat) (wires : List (BitVec (2 ^ n))) : List Gate → List (BitVec (2 ^ n))
  | [] => wires
  | g :: gs => evalGatesSlice n (wires ++ [evalGateSlice n wires g]) gs

/-- Output bit-slices of circuit `c` over all `2^n` inputs simultaneously. -/
def evalSlice (c : Circuit) (n : Nat) : List (BitVec (2 ^ n)) :=
  let wires := evalGatesSlice n (initWiresSlice n) c.gates
  c.outputs.map (fun w => wires.getD w 0)

/-- Read the `n`-bit output for input `x` from a list of `n` output bit-slices. -/
def readSlices (n : Nat) (slices : List (BitVec (2 ^ n))) (x : BitVec n) : BitVec n :=
  bvOfFn n (fun i => (slices.getD i 0).getLsbD x.toNat)

/-- Build the exact list of `n` bit-slices of any function `f : BitVec n → BitVec n`. -/
def funcToSlices (n : Nat) (f : BitVec n → BitVec n) : List (BitVec (2 ^ n)) :=
  (List.range n).map (fun i =>
    bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD i))

/-! ### Pure-Kernel Soundness Proof: Bit-Sliced Evaluation = Exact Single-Input Semantics -/

private theorem getD_map_eq {α β : Type} (f : α → β) (l : List α) (i : Nat) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  induction l generalizing i with
  | nil => simp [List.getD]
  | cons hd tl ih =>
    cases i with
    | zero => simp [List.getD]
    | succ j => exact ih j

private theorem getLsbD_inputSlice (n i : Nat) (x : BitVec n) :
    (inputSlice n i).getLsbD x.toNat = x.getLsbD i := by
  have hx : x.toNat < 2 ^ n := x.isLt
  rw [inputSlice, getLsbD_bvOfFnPow2]
  simp [hx, BitVec.getLsbD]

private theorem initWiresSlice_getLsbD (n : Nat) (x : BitVec n) :
    (initWiresSlice n).map (fun v => v.getLsbD x.toNat) = initWiresBool n x := by
  simp only [initWiresSlice, initWiresBool, List.map_map]
  apply List.map_congr_left
  intro i _
  exact getLsbD_inputSlice n i x

private theorem evalGateSlice_getLsbD (n : Nat) (wires : List (BitVec (2 ^ n))) (g : Gate)
    (x : BitVec n) :
    (evalGateSlice n wires g).getLsbD x.toNat =
      evalGateBool (wires.map (fun v => v.getLsbD x.toNat)) g := by
  have hx : x.toNat < 2 ^ n := x.isLt
  have hzero : (0 : BitVec (2 ^ n)).getLsbD x.toNat = false := by simp
  have ha : (wires.map (fun v => v.getLsbD x.toNat)).getD g.a false =
      (wires.getD g.a 0).getLsbD x.toNat := by
    rw [← hzero, getD_map_eq (fun v : BitVec (2 ^ n) => v.getLsbD x.toNat) wires g.a 0]
  have hb : (wires.map (fun v => v.getLsbD x.toNat)).getD g.b false =
      (wires.getD g.b 0).getLsbD x.toNat := by
    rw [← hzero, getD_map_eq (fun v : BitVec (2 ^ n) => v.getLsbD x.toNat) wires g.b 0]
  cases h : g.op
  · simp only [evalGateSlice, evalGateBool, h, BitVec.getLsbD_and, ha, hb]
  · simp only [evalGateSlice, evalGateBool, h, BitVec.getLsbD_xor, ha, hb]
  · simp only [evalGateSlice, evalGateBool, h, BitVec.getLsbD_not, BitVec.getLsbD_xor, ha, hb, hx,
      decide_true, Bool.true_and]
  · simp only [evalGateSlice, evalGateBool, h, BitVec.getLsbD_not, ha, hx, decide_true, Bool.true_and]

private theorem evalGatesSlice_getLsbD (n : Nat) (gs : List Gate)
    (wires : List (BitVec (2 ^ n))) (x : BitVec n) :
    (evalGatesSlice n wires gs).map (fun v => v.getLsbD x.toNat) =
      evalGatesBool (wires.map (fun v => v.getLsbD x.toNat)) gs := by
  induction gs generalizing wires with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGatesSlice, evalGatesBool]
    rw [ih]
    simp [List.map_append, evalGateSlice_getLsbD]

/-- **Universal Bit-Slicing Soundness Theorem**:
    For EVERY circuit `c` and EVERY input `x : BitVec n`, reading the `x`-th bit
    out of `c.evalSlice n` equals the exact gate-by-gate evaluation `c.evalBitVec n x`. -/
theorem evalSlice_sound (c : Circuit) (n : Nat) (x : BitVec n) :
    c.evalBitVec n x = readSlices n (c.evalSlice n) x := by
  simp only [evalBitVec, evalSlice, packBits, readSlices]
  congr 1
  funext i
  have hzero : (0 : BitVec (2 ^ n)).getLsbD x.toNat = false := by simp
  have hmap := evalGatesSlice_getLsbD n c.gates (initWiresSlice n) x
  rw [initWiresSlice_getLsbD] at hmap
  rw [← hmap]
  have h1 : (c.outputs.map (fun w =>
      ((evalGatesSlice n (initWiresSlice n) c.gates).map (fun v => v.getLsbD x.toNat)).getD w false)).getD i false =
      ((c.outputs.map (fun w => (evalGatesSlice n (initWiresSlice n) c.gates).getD w 0)).map
        (fun v => v.getLsbD x.toNat)).getD i false := by
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro w _
    simp only [Function.comp_apply]
    rw [← hzero, getD_map_eq (fun v : BitVec (2 ^ n) => v.getLsbD x.toNat)]
  rw [h1, ← hzero]
  exact getD_map_eq (fun v : BitVec (2 ^ n) => v.getLsbD x.toNat)
    (c.outputs.map (fun w => (evalGatesSlice n (initWiresSlice n) c.gates).getD w 0)) i 0

/-- Reading back `funcToSlices n f` recovers `f x` identically for every `x : BitVec n`. -/
theorem readSlices_funcToSlices (n : Nat) (f : BitVec n → BitVec n) (x : BitVec n) :
    readSlices n (funcToSlices n f) x = f x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [readSlices, funcToSlices, getLsbD_bvOfFn, hi, decide_true, Bool.true_and]
  have hget : ((List.range n).map (fun j =>
      bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD j))).getD i 0 =
      bvOfFnPow2 n (fun k => (f (BitVec.ofNat n k)).getLsbD i) := by
    simp [List.getD, hi]
  rw [hget]
  have hx : x.toNat < 2 ^ n := x.isLt
  rw [getLsbD_bvOfFnPow2]
  simp [hx]

/-- **Main Circuit Equivalence Bridge**:
    If `c.evalSlice n = funcToSlices n f`, then `c.evalBitVec n x = f x` for ALL `x : BitVec n`. -/
theorem evalBitVec_eq_of_evalSlice_eq (c : Circuit) (n : Nat) (f : BitVec n → BitVec n)
    (h : c.evalSlice n = funcToSlices n f) :
    ∀ x : BitVec n, c.evalBitVec n x = f x := by
  intro x
  rw [evalSlice_sound, h, readSlices_funcToSlices]

/-- Same bridge when comparing against a pre-evaluated slice list `S` with proof `S = funcToSlices n f`. -/
theorem evalBitVec_eq_of_slices_eq (c : Circuit) (n : Nat) (f : BitVec n → BitVec n)
    (S : List (BitVec (2 ^ n)))
    (hc : c.evalSlice n = S) (hf : S = funcToSlices n f) :
    ∀ x : BitVec n, c.evalBitVec n x = f x :=
  evalBitVec_eq_of_evalSlice_eq c n f (hc.trans hf)

/-! ### Zero-Blowup Trace Certificates for Instant Pure-Kernel Verification -/

/-- Two-level 16-way lookup (max kernel depth ≤ 24 for up to 256 wires!). -/
def get16 {α : Type} (t : Array (Array α)) (idx : Nat) (d : α) : α :=
  (t.getD (idx >>> 4) #[]).getD (idx &&& 0xf) d

/-- Check that every gate `k` in `gs` matches its concrete truth-table entry `get16 trace (w + k) 0`. -/
def checkSliceGates (n : Nat) (trace : Array (Array (BitVec (2 ^ n)))) (w : Nat) : List Gate → Bool
  | [] => true
  | g :: gs =>
    let va := get16 trace g.a 0
    let vb := get16 trace g.b 0
    let expected := match g.op with
      | .and  => va &&& vb
      | .xor  => va ^^^ vb
      | .xnor => ~~~(va ^^^ vb)
      | .not  => ~~~va
    (get16 trace w 0 == expected) && checkSliceGates n trace (w + 1) gs

/-- Prove `evalBitVec` directly from a verified concrete wire-slice trace (O(m) kernel check!). -/
theorem evalBitVec_eq_of_sliceTrace (c : Circuit) (n : Nat) (f : BitVec n → BitVec n)
    (trace : Array (Array (BitVec (2 ^ n))))
    (S : List (BitVec (2 ^ n)))
    (hwf : c.wf = true)
    (hIn : c.nIn = n)
    (hinit : (List.range n).all (fun i => get16 trace i 0 == inputSlice n i) = true)
    (hgates : checkSliceGates n trace n c.gates = true)
    (houts : c.outputs.map (fun w => get16 trace w 0) = S)
    (hf : S = funcToSlices n f) :
    ∀ x : BitVec n, c.evalBitVec n x = f x := by
  intro x
  have hwf_gates : wfGates n c.gates = true := by
    simp only [wf, hIn, Bool.and_eq_true] at hwf
    exact hwf.1.2
  have htrace_inv : ∀ (gs : List Gate) (wires : List Bool),
      wfGates wires.length gs = true →
      checkSliceGates n trace wires.length gs = true →
      (∀ w, w < wires.length → wires.getD w false = (get16 trace w 0).getLsbD x.toNat) →
      ∀ w, w < wires.length + gs.length →
        (evalGatesBool wires gs).getD w false = (get16 trace w 0).getLsbD x.toNat := by
    intro gs
    induction gs with
    | nil => intro wires _ _ hinv w hw; exact hinv w (by simpa using hw)
    | cons g gs ih =>
      intro wires hwg hcg hinv w hw
      simp only [wfGates, Bool.and_eq_true] at hwg
      simp only [checkSliceGates, Bool.and_eq_true, beq_iff_eq] at hcg
      simp only [evalGatesBool]
      have hlen : (wires ++ [evalGateBool wires g]).length = wires.length + 1 := by simp
      have hnew : evalGateBool wires g = (get16 trace wires.length 0).getLsbD x.toNat := by
        rw [hcg.1]
        have hx : x.toNat < 2 ^ n := x.isLt
        cases hop : g.op
        · simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at hwg
          simp only [evalGateBool, hop, BitVec.getLsbD_and, hinv g.a hwg.1.1, hinv g.b hwg.1.2]
        · simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at hwg
          simp only [evalGateBool, hop, BitVec.getLsbD_xor, hinv g.a hwg.1.1, hinv g.b hwg.1.2]
        · simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at hwg
          simp only [evalGateBool, hop, BitVec.getLsbD_not, BitVec.getLsbD_xor, hx, decide_true, Bool.true_and,
            hinv g.a hwg.1.1, hinv g.b hwg.1.2]
        · simp only [hop, decide_eq_true_eq] at hwg
          simp only [evalGateBool, hop, BitVec.getLsbD_not, hx, decide_true, Bool.true_and, hinv g.a hwg.1]
      have hinv' : ∀ u, u < (wires ++ [evalGateBool wires g]).length →
          (wires ++ [evalGateBool wires g]).getD u false = (get16 trace u 0).getLsbD x.toNat := by
        intro u hu
        rw [hlen] at hu
        by_cases hlt : u < wires.length
        · have hget : (wires ++ [evalGateBool wires g]).getD u false = wires.getD u false := by
            simp [List.getD, List.getElem?_append_left hlt]
          rw [hget]; exact hinv u hlt
        · have heq : u = wires.length := by omega
          subst heq
          have hget : (wires ++ [evalGateBool wires g]).getD wires.length false = evalGateBool wires g := by
            simp [List.getD]
          rw [hget]; exact hnew
      apply ih (wires ++ [evalGateBool wires g]) (by rw [hlen]; exact hwg.2) (by rw [hlen]; exact hcg.2) hinv'
      rw [hlen]; simp only [List.length_cons] at hw; omega
  have hinit_len : (initWiresBool n x).length = n := by simp [initWiresBool]
  have hinit_inv : ∀ w, w < (initWiresBool n x).length →
      (initWiresBool n x).getD w false = (get16 trace w 0).getLsbD x.toNat := by
    intro w hw
    rw [hinit_len] at hw
    have hmem : w ∈ List.range n := List.mem_range.mpr hw
    have heq := beq_iff_eq.mp (List.all_eq_true.mp hinit w hmem)
    rw [heq, getLsbD_inputSlice]
    simp [initWiresBool, List.getD, hw]
  have hall_w := htrace_inv c.gates (initWiresBool n x) (by rw [hinit_len]; exact hwf_gates)
    (by rw [hinit_len]; exact hgates) hinit_inv
  rw [hinit_len] at hall_w
  have hwf_outs : ∀ w ∈ c.outputs, w < n + c.gates.length := by
    simp only [wf, hIn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
    exact hwf.2
  rw [← readSlices_funcToSlices n f x, ← hf, ← houts]
  simp only [evalBitVec, packBits, readSlices]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_bvOfFn, getLsbD_bvOfFn]
  simp only [hi, decide_true, Bool.true_and]
  have hzero : (0 : BitVec (2 ^ n)).getLsbD x.toNat = false := by simp
  rw [← hzero, ← getD_map_eq (fun v : BitVec (2 ^ n) => v.getLsbD x.toNat)]
  rw [hzero]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro w hw
  exact hall_w w (hwf_outs w hw)

/-- Check that every gate `k` in `gs` matches its concrete depth entry `get16 trace (w + k) 0`. -/
def checkDepthGates (isAndDepth : Bool) (trace : Array (Array Nat)) (w : Nat) : List Gate → Bool
  | [] => true
  | g :: gs =>
    let da := get16 trace g.a 0
    let db := get16 trace g.b 0
    let d := match g.op with
      | .and  => max da db + 1
      | .xor  => if isAndDepth then max da db else max da db + 1
      | .xnor => if isAndDepth then max da db else max da db + 1
      | .not  => if isAndDepth then da else da + 1
    (get16 trace w 0 == d) && checkDepthGates isAndDepth trace (w + 1) gs

private theorem foldl_depthStep_eq_trace (isAndDepth : Bool) (trace : Array (Array Nat)) :
    ∀ (gs : List Gate) (acc : Array Nat),
      wfGates acc.size gs = true →
      checkDepthGates isAndDepth trace acc.size gs = true →
      (∀ w, w < acc.size → acc.getD w 0 = get16 trace w 0) →
      ∀ w, w < acc.size + gs.length →
        (gs.foldl (depthStep isAndDepth) acc).getD w 0 = get16 trace w 0 := by
  intro gs
  induction gs with
  | nil => intro acc _ _ hinv w hw; exact hinv w (by simpa using hw)
  | cons g gs ih =>
    intro acc hwg hcg hinv w hw
    simp only [wfGates, Bool.and_eq_true] at hwg
    simp only [checkDepthGates, Bool.and_eq_true, beq_iff_eq] at hcg
    simp only [List.foldl]
    have hsz : (depthStep isAndDepth acc g).size = acc.size + 1 := by simp [depthStep]
    have hval : (depthStep isAndDepth acc g).getD acc.size 0 = get16 trace acc.size 0 := by
      have hpush : (depthStep isAndDepth acc g).getD acc.size 0 =
          match g.op with
          | .and  => max (acc.getD g.a 0) (acc.getD g.b 0) + 1
          | .xor  => if isAndDepth then max (acc.getD g.a 0) (acc.getD g.b 0) else max (acc.getD g.a 0) (acc.getD g.b 0) + 1
          | .xnor => if isAndDepth then max (acc.getD g.a 0) (acc.getD g.b 0) else max (acc.getD g.a 0) (acc.getD g.b 0) + 1
          | .not  => if isAndDepth then acc.getD g.a 0 else acc.getD g.a 0 + 1 := by
        simp [depthStep, Array.getD]
      rw [hpush, hcg.1]
      cases hop : g.op
      · simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at hwg
        rw [hinv g.a hwg.1.1, hinv g.b hwg.1.2]
      · simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at hwg
        rw [hinv g.a hwg.1.1, hinv g.b hwg.1.2]
      · simp only [hop, Bool.and_eq_true, decide_eq_true_eq] at hwg
        rw [hinv g.a hwg.1.1, hinv g.b hwg.1.2]
      · simp only [hop, decide_eq_true_eq] at hwg
        rw [hinv g.a hwg.1]
    have hinv' : ∀ u, u < (depthStep isAndDepth acc g).size →
        (depthStep isAndDepth acc g).getD u 0 = get16 trace u 0 := by
      intro u hu
      rw [hsz] at hu
      by_cases hlt : u < acc.size
      · have hlt' : u < acc.size + 1 := Nat.lt_succ_of_lt hlt
        have hget : (depthStep isAndDepth acc g).getD u 0 = acc.getD u 0 := by
          simp [depthStep, Array.getD, hlt, hlt', Array.getElem_push_lt]
        rw [hget]; exact hinv u hlt
      · have heq : u = acc.size := by omega
        subst heq; exact hval
    apply ih (depthStep isAndDepth acc g) (by rw [hsz]; exact hwg.2) (by rw [hsz]; exact hcg.2) hinv'
    rw [hsz]; simp only [List.length_cons] at hw; omega

/-- Prove exact `c.andDepth = d` directly from a concrete 16-way depth trace. -/
theorem andDepth_eq_of_trace (c : Circuit) (trace : Array (Array Nat)) (d : Nat)
    (hwf : c.wf = true)
    (hinit : (List.range c.nIn).all (fun i => get16 trace i 0 == 0) = true)
    (hgates : checkDepthGates true trace c.nIn c.gates = true)
    (hout : c.outputs.foldl (fun acc w => max acc (get16 trace w 0)) 0 = d) :
    c.andDepth = d := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hall := foldl_depthStep_eq_trace true trace c.gates (Array.replicate c.nIn 0)
    (by simpa using hwf.1.2) (by simpa using hgates)
    (fun w hw => by
      simp only [Array.size_replicate] at hw
      have h0 : get16 trace w 0 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hinit w (List.mem_range.mpr hw))
      rw [h0]; simp [Array.getD, hw])
  simp only [Array.size_replicate] at hall
  rw [← hout]
  simp only [andDepth, wireAndDepths]
  suffices ∀ (l : List Nat) (init : Nat), (∀ w ∈ l, w < c.nIn + c.gates.length) →
      l.foldl (fun acc w => max acc ((c.gates.foldl (depthStep true) (Array.replicate c.nIn 0)).getD w 0)) init =
      l.foldl (fun acc w => max acc (get16 trace w 0)) init from this c.outputs 0 hwf.2
  intro l
  induction l with
  | nil => intro init _; rfl
  | cons hd tl ih =>
    intro init hmem
    simp only [List.foldl]
    rw [hall hd (hmem hd (List.mem_cons_self ..))]
    exact ih _ (fun w hw => hmem w (List.mem_cons_of_mem hd hw))

/-- Prove exact `c.logicDepth = d` directly from a concrete 16-way depth trace. -/
theorem logicDepth_eq_of_trace (c : Circuit) (trace : Array (Array Nat)) (d : Nat)
    (hwf : c.wf = true)
    (hinit : (List.range c.nIn).all (fun i => get16 trace i 0 == 0) = true)
    (hgates : checkDepthGates false trace c.nIn c.gates = true)
    (hout : c.outputs.foldl (fun acc w => max acc (get16 trace w 0)) 0 = d) :
    c.logicDepth = d := by
  simp only [wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  have hall := foldl_depthStep_eq_trace false trace c.gates (Array.replicate c.nIn 0)
    (by simpa using hwf.1.2) (by simpa using hgates)
    (fun w hw => by
      simp only [Array.size_replicate] at hw
      have h0 : get16 trace w 0 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hinit w (List.mem_range.mpr hw))
      rw [h0]; simp [Array.getD, hw])
  simp only [Array.size_replicate] at hall
  rw [← hout]
  simp only [logicDepth, wireLogicDepths]
  suffices ∀ (l : List Nat) (init : Nat), (∀ w ∈ l, w < c.nIn + c.gates.length) →
      l.foldl (fun acc w => max acc ((c.gates.foldl (depthStep false) (Array.replicate c.nIn 0)).getD w 0)) init =
      l.foldl (fun acc w => max acc (get16 trace w 0)) init from this c.outputs 0 hwf.2
  intro l
  induction l with
  | nil => intro init _; rfl
  | cons hd tl ih =>
    intro init hmem
    simp only [List.foldl]
    rw [hall hd (hmem hd (List.mem_cons_self ..))]
    exact ih _ (fun w hw => hmem w (List.mem_cons_of_mem hd hw))

/-! ### 4-Step Chunked Pure-Kernel Checkers (Zero `maxRecDepth` Hacks for 126–256+ Gate Circuits) -/

def listLen4 {α : Type} : List α → Nat
  | [] => 0
  | [_] => 1
  | [_, _] => 2
  | [_, _, _] => 3
  | _ :: _ :: _ :: _ :: tl => 4 + listLen4 tl

theorem listLen_eq_4 {α : Type} : ∀ l : List α, l.length = listLen4 l
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | [_, _, _] => rfl
  | _ :: _ :: _ :: _ :: tl => by
    simp only [List.length_cons, listLen4, listLen_eq_4 tl]; omega

def countOp4 (op : GateOp) : List Gate → Nat
  | [] => 0
  | [g1] => if g1.op == op then 1 else 0
  | [g1, g2] => (if g1.op == op then 1 else 0) + (if g2.op == op then 1 else 0)
  | [g1, g2, g3] =>
      (if g1.op == op then 1 else 0) + (if g2.op == op then 1 else 0) +
      (if g3.op == op then 1 else 0)
  | g1 :: g2 :: g3 :: g4 :: tl =>
      (if g1.op == op then 1 else 0) + (if g2.op == op then 1 else 0) +
      (if g3.op == op then 1 else 0) + (if g4.op == op then 1 else 0) +
      countOp4 op tl

private theorem filter_len_cons (op : GateOp) (g : Gate) (gs : List Gate) :
    ((g :: gs).filter (·.op == op)).length =
    (if g.op == op then 1 else 0) + (gs.filter (·.op == op)).length := by
  cases h : (g.op == op) <;> simp [List.filter, h] <;> omega

theorem countOp_eq_4 (op : GateOp) : ∀ gs : List Gate, (gs.filter (·.op == op)).length = countOp4 op gs
  | [] => rfl
  | [g1] => by simp [countOp4, filter_len_cons]
  | [g1, g2] => by simp [countOp4, filter_len_cons]
  | [g1, g2, g3] => by simp [countOp4, filter_len_cons]; omega
  | g1 :: g2 :: g3 :: g4 :: tl => by
    rw [filter_len_cons, filter_len_cons, filter_len_cons, filter_len_cons, countOp_eq_4 op tl]
    simp only [countOp4]; omega

def wfGateOne (w : Nat) (g : Gate) : Bool :=
  match g.op with
  | .not => g.a < w
  | _    => g.a < w && g.b < w

def wfGates4 (w : Nat) : List Gate → Bool
  | [] => true
  | [g1] => wfGateOne w g1
  | [g1, g2] => wfGateOne w g1 && wfGateOne (w + 1) g2
  | [g1, g2, g3] => wfGateOne w g1 && wfGateOne (w + 1) g2 && wfGateOne (w + 2) g3
  | g1 :: g2 :: g3 :: g4 :: tl =>
      wfGateOne w g1 && wfGateOne (w + 1) g2 && wfGateOne (w + 2) g3 && wfGateOne (w + 3) g4 &&
      wfGates4 (w + 4) tl

private theorem wfGates_cons_eq (w : Nat) (g : Gate) (gs : List Gate) :
    wfGates w (g :: gs) = (wfGateOne w g && wfGates (w + 1) gs) := rfl

theorem wfGates_eq_4 (w : Nat) : ∀ gs : List Gate, wfGates w gs = wfGates4 w gs
  | [] => rfl
  | [_] => by simp [wfGates, wfGates4, wfGateOne]
  | [_, _] => by simp [wfGates, wfGates4, wfGateOne]
  | [_, _, _] => by
    have h2 : w + 1 + 1 = w + 2 := by omega
    simp [wfGates, wfGates4, wfGateOne, Bool.and_assoc, h2]
  | _ :: _ :: _ :: _ :: tl => by
    simp only [wfGates_cons_eq, wfGates4, Bool.and_assoc]
    have h4 : w + 1 + 1 + 1 + 1 = w + 4 := by omega
    have h3 : w + 1 + 1 + 1 = w + 3 := by omega
    have h2 : w + 1 + 1 = w + 2 := by omega
    rw [h2, h3, h4, wfGates_eq_4 (w + 4) tl]

def wf4 (c : Circuit) : Bool :=
  c.outputs.length == c.nOut &&
  wfGates4 c.nIn c.gates &&
  c.outputs.all (fun w => w < c.nIn + listLen4 c.gates)

theorem wf_of_wf4 (c : Circuit) (h : c.wf4 = true) : c.wf = true := by
  simpa only [wf, wf4, wfGates_eq_4, listLen_eq_4] using h

theorem totalGates_of_4 (c : Circuit) (k : Nat) (h : listLen4 c.gates = k) : c.totalGates = k := by
  rw [totalGates, listLen_eq_4, h]

theorem countAnd_of_4 (c : Circuit) (k : Nat) (h : countOp4 .and c.gates = k) : c.countAnd = k := by
  rw [countAnd, countOp_eq_4, h]

theorem countXor_of_4 (c : Circuit) (k : Nat) (h : countOp4 .xor c.gates = k) : c.countXor = k := by
  rw [countXor, countOp_eq_4, h]

theorem countXnor_of_4 (c : Circuit) (k : Nat) (h : countOp4 .xnor c.gates = k) : c.countXnor = k := by
  rw [countXnor, countOp_eq_4, h]

theorem countNot_of_4 (c : Circuit) (k : Nat) (h : countOp4 .not c.gates = k) : c.countNot = k := by
  rw [countNot, countOp_eq_4, h]

def checkSliceGateOne (n : Nat) (trace : Array (Array (BitVec (2 ^ n)))) (w : Nat) (g : Gate) : Bool :=
  let va := get16 trace g.a 0
  let vb := get16 trace g.b 0
  let expected := match g.op with
    | .and  => va &&& vb
    | .xor  => va ^^^ vb
    | .xnor => ~~~(va ^^^ vb)
    | .not  => ~~~va
  get16 trace w 0 == expected

def checkSliceGates4 (n : Nat) (trace : Array (Array (BitVec (2 ^ n)))) (w : Nat) : List Gate → Bool
  | [] => true
  | [g1] => checkSliceGateOne n trace w g1
  | [g1, g2] => checkSliceGateOne n trace w g1 && checkSliceGateOne n trace (w + 1) g2
  | [g1, g2, g3] =>
      checkSliceGateOne n trace w g1 && checkSliceGateOne n trace (w + 1) g2 &&
      checkSliceGateOne n trace (w + 2) g3
  | g1 :: g2 :: g3 :: g4 :: tl =>
      checkSliceGateOne n trace w g1 && checkSliceGateOne n trace (w + 1) g2 &&
      checkSliceGateOne n trace (w + 2) g3 && checkSliceGateOne n trace (w + 3) g4 &&
      checkSliceGates4 n trace (w + 4) tl

private theorem checkSliceGates_cons_eq (n : Nat) (trace : Array (Array (BitVec (2 ^ n))))
    (w : Nat) (g : Gate) (gs : List Gate) :
    checkSliceGates n trace w (g :: gs) =
      (checkSliceGateOne n trace w g && checkSliceGates n trace (w + 1) gs) := rfl

theorem checkSliceGates_eq_4 (n : Nat) (trace : Array (Array (BitVec (2 ^ n)))) (w : Nat) :
    ∀ gs : List Gate, checkSliceGates n trace w gs = checkSliceGates4 n trace w gs
  | [] => rfl
  | [_] => by simp [checkSliceGates, checkSliceGates4, checkSliceGateOne]
  | [_, _] => by simp [checkSliceGates, checkSliceGates4, checkSliceGateOne]
  | [_, _, _] => by
    have h2 : w + 1 + 1 = w + 2 := by omega
    simp [checkSliceGates, checkSliceGates4, checkSliceGateOne, Bool.and_assoc, h2]
  | _ :: _ :: _ :: _ :: tl => by
    simp only [checkSliceGates_cons_eq, checkSliceGates4, Bool.and_assoc]
    have h4 : w + 1 + 1 + 1 + 1 = w + 4 := by omega
    have h3 : w + 1 + 1 + 1 = w + 3 := by omega
    have h2 : w + 1 + 1 = w + 2 := by omega
    rw [h2, h3, h4, checkSliceGates_eq_4 n trace (w + 4) tl]

def checkDepthGateOne (isAndDepth : Bool) (trace : Array (Array Nat)) (w : Nat) (g : Gate) : Bool :=
  let da := get16 trace g.a 0
  let db := get16 trace g.b 0
  let d := match g.op with
    | .and  => max da db + 1
    | .xor  => if isAndDepth then max da db else max da db + 1
    | .xnor => if isAndDepth then max da db else max da db + 1
    | .not  => if isAndDepth then da else da + 1
  get16 trace w 0 == d

def checkDepthGates4 (isAndDepth : Bool) (trace : Array (Array Nat)) (w : Nat) : List Gate → Bool
  | [] => true
  | [g1] => checkDepthGateOne isAndDepth trace w g1
  | [g1, g2] => checkDepthGateOne isAndDepth trace w g1 && checkDepthGateOne isAndDepth trace (w + 1) g2
  | [g1, g2, g3] =>
      checkDepthGateOne isAndDepth trace w g1 && checkDepthGateOne isAndDepth trace (w + 1) g2 &&
      checkDepthGateOne isAndDepth trace (w + 2) g3
  | g1 :: g2 :: g3 :: g4 :: tl =>
      checkDepthGateOne isAndDepth trace w g1 && checkDepthGateOne isAndDepth trace (w + 1) g2 &&
      checkDepthGateOne isAndDepth trace (w + 2) g3 && checkDepthGateOne isAndDepth trace (w + 3) g4 &&
      checkDepthGates4 isAndDepth trace (w + 4) tl

private theorem checkDepthGates_cons_eq (isAndDepth : Bool) (trace : Array (Array Nat))
    (w : Nat) (g : Gate) (gs : List Gate) :
    checkDepthGates isAndDepth trace w (g :: gs) =
      (checkDepthGateOne isAndDepth trace w g && checkDepthGates isAndDepth trace (w + 1) gs) := rfl

theorem checkDepthGates_eq_4 (isAndDepth : Bool) (trace : Array (Array Nat)) (w : Nat) :
    ∀ gs : List Gate, checkDepthGates isAndDepth trace w gs = checkDepthGates4 isAndDepth trace w gs
  | [] => rfl
  | [_] => by simp [checkDepthGates, checkDepthGates4, checkDepthGateOne]
  | [_, _] => by simp [checkDepthGates, checkDepthGates4, checkDepthGateOne]
  | [_, _, _] => by
    have h2 : w + 1 + 1 = w + 2 := by omega
    simp [checkDepthGates, checkDepthGates4, checkDepthGateOne, Bool.and_assoc, h2]
  | _ :: _ :: _ :: _ :: tl => by
    simp only [checkDepthGates_cons_eq, checkDepthGates4, Bool.and_assoc]
    have h4 : w + 1 + 1 + 1 + 1 = w + 4 := by omega
    have h3 : w + 1 + 1 + 1 = w + 3 := by omega
    have h2 : w + 1 + 1 = w + 2 := by omega
    rw [h2, h3, h4, checkDepthGates_eq_4 isAndDepth trace (w + 4) tl]

theorem evalBitVec_eq_of_sliceTrace4 (c : Circuit) (n : Nat) (f : BitVec n → BitVec n)
    (trace : Array (Array (BitVec (2 ^ n))))
    (S : List (BitVec (2 ^ n)))
    (hwf : c.wf4 = true)
    (hIn : c.nIn = n)
    (hinit : (List.range n).all (fun i => get16 trace i 0 == inputSlice n i) = true)
    (hgates : checkSliceGates4 n trace n c.gates = true)
    (houts : c.outputs.map (fun w => get16 trace w 0) = S)
    (hf : S = funcToSlices n f) :
    ∀ x : BitVec n, c.evalBitVec n x = f x :=
  evalBitVec_eq_of_sliceTrace c n f trace S (wf_of_wf4 c hwf) hIn hinit
    (by rw [checkSliceGates_eq_4]; exact hgates) houts hf

theorem andDepth_eq_of_trace4 (c : Circuit) (trace : Array (Array Nat)) (d : Nat)
    (hwf : c.wf4 = true)
    (hinit : (List.range c.nIn).all (fun i => get16 trace i 0 == 0) = true)
    (hgates : checkDepthGates4 true trace c.nIn c.gates = true)
    (hout : c.outputs.foldl (fun acc w => max acc (get16 trace w 0)) 0 = d) :
    c.andDepth = d :=
  andDepth_eq_of_trace c trace d (wf_of_wf4 c hwf) hinit
    (by rw [checkDepthGates_eq_4]; exact hgates) hout

theorem logicDepth_eq_of_trace4 (c : Circuit) (trace : Array (Array Nat)) (d : Nat)
    (hwf : c.wf4 = true)
    (hinit : (List.range c.nIn).all (fun i => get16 trace i 0 == 0) = true)
    (hgates : checkDepthGates4 false trace c.nIn c.gates = true)
    (hout : c.outputs.foldl (fun acc w => max acc (get16 trace w 0)) 0 = d) :
    c.logicDepth = d :=
  logicDepth_eq_of_trace c trace d (wf_of_wf4 c hwf) hinit
    (by rw [checkDepthGates_eq_4]; exact hgates) hout

end Circuit
end SboxAES108
