import NonUniqueEuler.Verify.RationalExpr
import NonUniqueEuler.Verify.Geometry
import NumericalCertificates.Auxiliary.Compose

namespace NonUniqueEuler.Verify.Contract.Cover

open NumericalCertificates
open scoped NumericalCertificates

/-- Each row contains the exact numerator and denominator of `lo, hi, x₀, x₁, y₀, y₁`. -/
abbrev Data (n : Nat) : TensorTy := ⟨.int, [n, 6, 2]⟩

private abbrev I0 : TensorTy := ⟨.int, []⟩
private abbrev R0 : TensorTy := ⟨.real, []⟩

/-- The universal test selects a cell of the run. -/
abbrev Tests : List TensorTy := [I0]

def index (i : Int) : Tuple Tensor Tests := .cons (fun _ => i) .nil

def coord {n : Nat} (i : Fin n) (j : Fin 6) (k : Fin 2) : Coord (Data n).shape :=
  Fin.cases i (Fin.cases j (Fin.cases k (fun x => x.elim0)))

def cellsTensor {n : Nat} (cells : Fin n → CellSpec) : Tensor (Data n) := fun i =>
  let c := cells (i 0)
  let q := ![c.lo, c.hi, c.rect.x0, c.rect.x1, c.rect.y0, c.rect.y1] (i 1)
  ![q.num, (q.den : Int)] (i 2)

def fieldQ {n : Nat} (p : Tensor (Data n)) (i : Fin n) (j : Fin 6) : Rat :=
  mkRat (p (coord i j 0)) (p (coord i j 1)).toNat

def cellsOf {n : Nat} (p : Tensor (Data n)) (i : Fin n) : CellSpec :=
  let q := fieldQ p i
  ⟨q 0, q 1, ⟨q 2, q 3, q 4, q 5⟩⟩

@[simp] theorem cellsOf_cellsTensor {n : Nat} (cells : Fin n → CellSpec) (i : Fin n) :
    cellsOf (cellsTensor cells) i = cells i := by
  let c := cells i
  change (⟨mkRat c.lo.num (Int.ofNat c.lo.den).toNat,
    mkRat c.hi.num (Int.ofNat c.hi.den).toNat,
    ⟨mkRat c.rect.x0.num (Int.ofNat c.rect.x0.den).toNat,
      mkRat c.rect.x1.num (Int.ofNat c.rect.x1.den).toNat,
      mkRat c.rect.y0.num (Int.ofNat c.rect.y0.den).toNat,
      mkRat c.rect.y1.num (Int.ofNat c.rect.y1.den).toNat⟩⟩ : CellSpec) = c
  cases c
  simp [Rat.mkRat_self]

private inductive Operand where
  | cell (column : Fin 6) (offset : Nat)
  | literal (q : Rat)

private inductive Check where
  | eq | lt | le

private inductive At where
  | every | first | last | next

private def part {Γ : List TensorTy} {n : Nat} (data : NumericalCertificates.Slot Γ (Data n))
    (i : NumericalCertificates.Slot Γ I0)
    (denom : Fin 2) : Operand → Step Γ I0
  | .cell j offset => ∑ᵀ over [data[a,b,c] as x, i as test] =>
      δ[a, test + .integer offset] * δ[b, .integer j.val] * δ[c, .integer denom.val] * x
  | .literal q => ∑ᵀ over [i] => .integer (![q.num, (q.den : Int)] denom)

private def residual {V : Kind → Type} : Check → Expr V .int → Expr V .int →
    Expr V .int → Expr V .int → Expr V .int
  | .eq => RationalDSL.eqResidual
  | .lt => RationalDSL.ltResidual
  | .le => RationalDSL.leResidual

private def mask {V : Kind → Type} (n : Nat) (i : Expr V .int) : At → Expr V .int
  | .every => 1
  | .first => δ[i, 0]
  | .last => δ[i + 1, .integer n]
  | .next => 1 - δ[i + 1, .integer n]

private def comparisonExpr {V : Kind → Type} (n : Nat) (scope : At) (check : Check)
    (i an ad bn bd : Expr V .int) : Expr V .real :=
  (mask n i scope * residual check an ad bn bd + (1 - mask n i scope)).toReal

private abbrev Slot0 (Γ : List TensorTy) := NumericalCertificates.Slot Γ I0

private def comparisonBody (n : Nat) (scope : At) (c : Check) :
    Expr (Variable [] [I0, I0, I0, I0, I0]) .real :=
  comparisonExpr n scope c
    (.var (.entry .here)) (.var (.entry (.next .here))) (.var (.entry (.next (.next .here))))
    (.var (.entry (.next (.next (.next .here))))) (.var (.entry (.next (.next (.next (.next .here))))))

private def finish {Γ : List TensorTy} (n : Nat) (scope : At) (c : Check)
    (row an ad bn bd : Slot0 Γ) : Step Γ R0 :=
  .sum (.cons row (.cons an (.cons ad (.cons bn (.cons bd .nil))))) (comparisonBody n scope c)

private def comparison (n : Nat) (scope : At) (check : Check) (a b : Operand) :
    Region (Data n) Tests :=
  ⟨[[]], tensorMap [data, i] =>
    letTensor an : I0 := part data i 0 a;
    letTensor ad : I0 := part data i 1 a;
    letTensor bn : I0 := part data i 0 b;
    letTensor bd : I0 := part data i 1 b;
    letTensor r : R0 := finish n scope check i an ad bn bd;
    yieldTensors [r]⟩

private def denominators (n : Nat) : Region (Data n) Tests :=
  ⟨[[6]], tensorMap [data, i] =>
    letTensor positive : ⟨.real, [6]⟩ := ∑ᵀ (j) over [data[a,b,c] as x, i as test] =>
      (δ[a, test] * δ[b, j] * δ[c, 1] * x).toReal;
    yieldTensors [positive]⟩

private def premise (n : Nat) : Region (Data n) Tests :=
  ⟨[[], []], tensorMap [_data, i] =>
    letTensor lower : R0 := ∑ᵀ over [i as j] => (j + 1).toReal;
    letTensor upper : R0 := ∑ᵀ over [i as j] => (.integer (max 1 n : Nat) - j).toReal;
    yieldTensors [lower, upper]⟩

private def nonemptyRun (n : Nat) : Region (Data n) Tests :=
  ⟨[[]], tensorMap [_data, i] =>
    letTensor size : R0 := ∑ᵀ over [i as _j] => (Expr.integer n).toReal;
    yieldTensors [size]⟩

private def checks (item : Item) (n : Nat) : List (Region (Data n) Tests) :=
  let lo := Operand.cell 0 0
  let hi := Operand.cell 1 0
  let x0 := Operand.cell 2 0
  let x1 := Operand.cell 3 0
  let y0 := Operand.cell 4 0
  let y1 := Operand.cell 5 0
  let every := comparison n .every
  [denominators n, comparison n .first .eq lo (.literal 0),
    comparison n .last .eq hi (.literal gmaxQ),
    comparison n .next .eq hi (.cell 0 1), every .lt lo hi] ++
  match item with
  | .count => [every .eq x0 (.literal rectA.x0), every .eq x1 (.literal rectA.x1),
      every .eq y0 (.literal rectA.y0), every .eq y1 (.literal rectA.y1)]
  | .gap => [every .eq x0 (.literal sigmaGap), every .lt x0 x1, every .lt y0 y1,
      every .le (.literal rectA.x0) x0, every .le x1 (.literal rectA.x1),
      every .le (.literal rectA.y0) y0, every .le y1 (.literal rectA.y1)]

/-- One cell ledger must pass each in-range index test. The tests enforce consecutive cuts,
positive widths and the prescribed rectangles. A zero-cell run also fails the test at zero. -/
def certificate (item : Item) (n : Nat) : Certificate (Data n) Tests where
  premise := premise n
  conclusion := (checks item n).foldr Region.inter (nonemptyRun n)

private def coord0 : Coord [] := fun i => i.elim0

local instance : Unique (Coord []) where
  default := coord0
  uniq _ := funext (fun i => i.elim0)

private theorem sumLedger {n : Nat} {M : Type} [AddCommMonoid M] (f : Coord [n, 6, 2] → M) :
    ∑ c, f c = ∑ i : Fin n, ∑ j : Fin 6, ∑ k : Fin 2, f (coord i j k) := by
  let e : Fin n × Fin 6 × Fin 2 ≃ Coord [n, 6, 2] :=
    ⟨fun (i, j, k) => coord i j k, fun c => (c 0, c 1, c 2), fun _ => rfl,
      fun c => funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun a => a.elim0))))⟩
  rw [← e.sum_comp, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => Fintype.sum_prod_type _

private def select {n : Nat} (p : Tensor (Data n)) (i : Int) (j : Fin 6) (k : Fin 2) : Int :=
  if h : 0 ≤ i ∧ i.toNat < n then p (coord ⟨i.toNat, h.2⟩ j k) else 0

private theorem sumSelect {n : Nat} (p : Tensor (Data n)) (i : Int) (j : Fin 6) (k : Fin 2) :
    (∑ c : Coord [n, 6, 2],
      (if ((c 0).val : Int) - i = 0 then 1 else 0) *
      (if ((c 1).val : Int) - j.val = 0 then 1 else 0) *
      (if ((c 2).val : Int) - k.val = 0 then 1 else 0) * p c) = select p i j k := by
  rw [sumLedger]
  change (∑ a : Fin n, ∑ b : Fin 6, ∑ c : Fin 2,
    (if (a.val : Int) - i = 0 then 1 else 0) *
    (if (b.val : Int) - j.val = 0 then 1 else 0) *
    (if (c.val : Int) - k.val = 0 then 1 else 0) * p (coord a b c)) = _
  have same {m : Nat} (a b : Fin m) : (a.val : Int) - b.val = 0 ↔ a = b := by
    rw [sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  by_cases h : 0 ≤ i ∧ i.toNat < n
  · let row : Fin n := ⟨i.toNat, h.2⟩
    have hr : (row.val : Int) = i := Int.toNat_of_nonneg h.1
    have hr' (a : Fin n) : (a.val : Int) - i = 0 ↔ a = row := by rw [← hr, same]
    rw [select, dite_eq_left h]
    simp [hr', same, ite_mul, row]
  · have miss (a : Fin n) : (a.val : Int) - i ≠ 0 := by
      intro he
      have ha := a.isLt
      omega
    simp [select, h, miss]

private def partValue {n : Nat} (p : Tensor (Data n)) (i : Int) (k : Fin 2) : Operand → Int
  | .cell j offset => select p (i + offset) j k
  | .literal q => ![q.num, (q.den : Int)] k

private theorem part_eval {Γ : List TensorTy} {n : Nat} (env : Tuple Tensor Γ)
    (d : NumericalCertificates.Slot Γ (Data n)) (i : NumericalCertificates.Slot Γ I0)
    (v : Int) (h : env.get i = fun _ => v) (k : Fin 2) (a : Operand) (o : Coord []) :
    (part d i k a).eval env o = partValue (env.get d) v k a := by
  cases a with
  | cell j offset =>
    change (∑ c : Coord [n, 6, 2], ∑ t : Coord [],
      (if ((c 0).val : Int) - (env.get i t + offset) = 0 then 1 else 0) *
      (if ((c 1).val : Int) - j.val = 0 then 1 else 0) *
      (if ((c 2).val : Int) - k.val = 0 then 1 else 0) * env.get d c) = _
    simp only [h, Fintype.sum_unique, partValue, sumSelect]
  | literal q =>
    change (∑ _ : Coord [], ![q.num, (q.den : Int)] k) = _
    simp [Coord, partValue]

theorem premise_mem_iff {n : Nat} {item : Item} (p : Tensor (Data n)) (i : Int) :
    (certificate item n).premise.Mem p (index i) ↔ 0 ≤ i ∧ i < max 1 n := by
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], ((i + 1 : Int) : ℝ)) ∧
    (∀ _ : Coord [], 0 < ∑ _ : Coord [], ((((max 1 n : Nat) : Int) - i : Int) : ℝ)) ∧ True) ↔ _
  simp only [Fintype.sum_unique, and_true, Int.cast_pos, forall_const]
  omega

private theorem nonemptyRun_mem {n : Nat} (p : Tensor (Data n)) (i : Int) :
    (nonemptyRun n).Mem p (index i) ↔ 0 < n := by
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], (((n : Int) : ℝ))) ∧ True) ↔ _
  simp [Coord]

private theorem denom_mem {n : Nat} (p : Tensor (Data n)) (i : Fin n) :
    (denominators n).Mem p (index i.val) ↔ ∀ j, 0 < p (coord i j 1) := by
  change ((∀ o : Coord [6], 0 < ∑ c : Coord [n, 6, 2], ∑ _ : Coord [],
    (((if ((c 0).val : Int) - i.val = 0 then 1 else 0) *
    (if ((c 1).val : Int) - (o 0).val = 0 then 1 else 0) *
    (if ((c 2).val : Int) - 1 = 0 then 1 else 0) * p c : Int) : ℝ)) ∧ True) ↔ _
  simp only [Fintype.sum_unique, ← Int.cast_sum, Int.cast_pos, and_true]
  have h (o : Coord [6]) :
      (∑ c : Coord [n, 6, 2], (if ((c 0).val : Int) - i.val = 0 then 1 else 0) *
        (if ((c 1).val : Int) - (o 0).val = 0 then 1 else 0) *
        (if ((c 2).val : Int) - 1 = 0 then 1 else 0) * p c) = p (coord i (o 0) 1) := by
    refine (sumSelect p i.val (o 0) 1).trans ?_
    rw [select]
    simp [i.isLt]
  simp only [h]
  refine ⟨fun h j => ?_, fun h o => h (o 0)⟩
  let o : Coord [6] := fun a => match a with
    | ⟨0, _⟩ => j
    | ⟨a + 1, ha⟩ => False.elim (by change a + 1 < 1 at ha; omega)
  exact h o

private def enabled (n : Nat) (i : Int) : At → Prop
  | .every => True
  | .first => i = 0
  | .last => i + 1 = n
  | .next => i + 1 ≠ n

private instance (n : Nat) (i : Int) (scope : At) : Decidable (enabled n i scope) := by
  cases scope <;> unfold enabled <;> infer_instance

private def raw (an ad bn bd : Int) : Check → Int
  | .eq => if bn * ad - an * bd = 0 then 1 else 0
  | .lt => bn * ad - an * bd
  | .le => bn * ad - an * bd + 1

private theorem residual_eval {V : Kind → Type} (e : ∀ {k}, V k → Scalar k)
    (an ad bn bd : Expr V .int) (c : Check) :
    (residual c an ad bn bd).eval e =
      raw (an.eval e) (ad.eval e) (bn.eval e) (bd.eval e) c := by cases c <;> rfl

private theorem mask_eval {V : Kind → Type} (e : ∀ {k}, V k → Scalar k)
    (n : Nat) (i : Expr V .int) (scope : At) :
    (mask n i scope).eval e = (if enabled n (i.eval e) scope then 1 else 0 : Int) := by
  cases scope with
  | every => rfl
  | first => change (if i.eval e - 0 = 0 then 1 else 0 : Int) = _; simp [enabled]
  | last => change (if i.eval e + 1 - n = 0 then 1 else 0 : Int) = _; simp [enabled, sub_eq_zero]
  | next =>
    change (1 - (if i.eval e + 1 - n = 0 then 1 else 0) : Int) = _
    by_cases h : i.eval e + 1 = n <;> simp [enabled, sub_eq_zero, h]

private theorem comparisonExpr_eval {V : Kind → Type} (e : ∀ {k}, V k → Scalar k)
    (n : Nat) (scope : At) (c : Check) (i an ad bn bd : Expr V .int) :
    (comparisonExpr n scope c i an ad bn bd).eval e =
      ((if enabled n (i.eval e) scope then
        raw (an.eval e) (ad.eval e) (bn.eval e) (bd.eval e) c else 1 : Int) : ℝ) := by
  change (((mask n i scope).eval e * (residual c an ad bn bd).eval e +
    (1 - (mask n i scope).eval e) : Int) : ℝ) = _
  rw [mask_eval, residual_eval]
  split <;> simp_all

private def varValue {s : Shape} {ts : List TensorTy} (o : Coord s)
    (xs : Tuple Tensor ts) (ps : Tuple Position ts) : {k : Kind} → Variable s ts k → Scalar k
  | _, .outputAxis a => (o a).val
  | _, .inputAxis r a => ((ps.get r) a).val
  | _, .entry r => (xs.get r) (ps.get r)

private theorem finish_eval {Γ : List TensorTy} (env : Tuple Tensor Γ) (n : Nat) (scope : At)
    (c : Check) (i an ad bn bd : Slot0 Γ) (o : Coord []) :
    (finish n scope c i an ad bn bd).eval env o =
      ((if enabled n (env.get i coord0) scope then raw (env.get an coord0) (env.get ad coord0)
        (env.get bn coord0) (env.get bd coord0) c else 1 : Int) : ℝ) := by
  let xs : Tuple Tensor [I0, I0, I0, I0, I0] :=
    .cons (env.get i) (.cons (env.get an) (.cons (env.get ad) (.cons (env.get bn)
      (.cons (env.get bd) .nil))))
  change (∑ i' : Coord [], ∑ an' : Coord [], ∑ ad' : Coord [], ∑ bn' : Coord [], ∑ bd' : Coord [],
    (comparisonBody n scope c).eval
      (varValue o xs (.cons i' (.cons an' (.cons ad' (.cons bn' (.cons bd' .nil))))))) = _
  simp only [Fintype.sum_unique, comparisonBody, comparisonExpr_eval]
  rfl

private theorem comparison_mem {n : Nat} (p : Tensor (Data n)) (i : Int) (scope : At)
    (c : Check) (a b : Operand) :
    (comparison n scope c a b).Mem p (index i) ↔ enabled n i scope →
      0 < raw (partValue p i 0 a) (partValue p i 1 a)
        (partValue p i 0 b) (partValue p i 1 b) c := by
  let orig : Tuple Tensor [Data n, I0] := .cons p (index i)
  let e1 := Tuple.cons ((part .here (.next .here) 0 a).eval orig) orig
  let e2 := Tuple.cons ((part (.next .here) (.next (.next .here)) 1 a).eval e1) e1
  let e3 := Tuple.cons ((part (.next (.next .here)) (.next (.next (.next .here))) 0 b).eval e2) e2
  let e4 := Tuple.cons ((part (.next (.next (.next .here))) (.next (.next (.next (.next .here)))) 1 b).eval e3) e3
  change ((∀ o : Coord [], 0 < (finish n scope c (.next (.next (.next (.next (.next .here)))))
    (.next (.next (.next .here))) (.next (.next .here)) (.next .here) .here).eval e4 o) ∧ True) ↔ _
  have ha := part_eval orig .here (.next .here) i rfl 0 a coord0
  have had := part_eval e1 (.next .here) (.next (.next .here)) i rfl 1 a coord0
  have hb := part_eval e2 (.next (.next .here)) (.next (.next (.next .here))) i rfl 0 b coord0
  have hbd := part_eval e3 (.next (.next (.next .here))) (.next (.next (.next (.next .here)))) i rfl 1 b coord0
  simp only [finish_eval, and_true, forall_const, Int.cast_pos]
  change 0 < (if enabled n i scope then raw
    ((part .here (.next .here) 0 a).eval orig coord0)
    ((part (.next .here) (.next (.next .here)) 1 a).eval e1 coord0)
    ((part (.next (.next .here)) (.next (.next (.next .here))) 0 b).eval e2 coord0)
    ((part (.next (.next (.next .here))) (.next (.next (.next (.next .here)))) 1 b).eval e3 coord0) c
    else 1) ↔ _
  rw [ha, had, hb, hbd]
  change 0 < (if enabled n i scope then raw (partValue p i 0 a) (partValue p i 1 a)
    (partValue p i 0 b) (partValue p i 1 b) c else 1) ↔ _
  by_cases h : enabled n i scope <;> simp [h]

private def relation (a b : Rat) : Check → Prop
  | .eq => a = b
  | .lt => a < b
  | .le => a ≤ b

theorem mkRat_eq_intDiv (a d : Int) (hd : 0 ≤ d) :
    mkRat a d.toNat = (a : Rat) / (d : Rat) := by
  rw [Rat.mkRat_eq_div, ← Int.cast_natCast, Int.toNat_of_nonneg hd]

private theorem raw_pos_iff (an ad bn bd : Int) (ha : 0 < ad) (hb : 0 < bd) (c : Check) :
    0 < raw an ad bn bd c ↔ relation (mkRat an ad.toNat) (mkRat bn bd.toNat) c := by
  have ha' : 0 < (ad : Rat) := by exact_mod_cast ha
  have hb' : 0 < (bd : Rat) := by exact_mod_cast hb
  rw [mkRat_eq_intDiv _ _ ha.le, mkRat_eq_intDiv _ _ hb.le]
  cases c with
  | eq =>
    simp only [raw, relation, div_eq_div_iff ha'.ne' hb'.ne']
    have h : bn * ad - an * bd = 0 ↔ (an : Rat) * bd = (bn : Rat) * ad := by
      rw [sub_eq_zero, eq_comm]; exact_mod_cast (Iff.rfl : an * bd = bn * ad ↔ _)
    by_cases he : bn * ad - an * bd = 0
    · simp [he, h.mp he]
    · simp [he, h.not.mp he]
  | lt =>
    simp only [raw, relation, sub_pos, div_lt_div_iff₀ ha' hb']
    exact_mod_cast (Iff.rfl : an * bd < bn * ad ↔ _)
  | le =>
    simp only [raw, relation, div_le_div_iff₀ ha' hb']
    have h : 0 < bn * ad - an * bd + 1 ↔ an * bd ≤ bn * ad := by omega
    rw [h]
    exact_mod_cast (Iff.rfl : an * bd ≤ bn * ad ↔ _)

private def partQ {n : Nat} (p : Tensor (Data n)) (i : Int) (a : Operand) : Rat :=
  mkRat (partValue p i 0 a) (partValue p i 1 a).toNat

private theorem comparison_mem_q {n : Nat} (p : Tensor (Data n)) (i : Int) (scope : At)
    (c : Check) (a b : Operand)
    (h : enabled n i scope → 0 < partValue p i 1 a ∧ 0 < partValue p i 1 b) :
    (comparison n scope c a b).Mem p (index i) ↔ enabled n i scope →
      relation (partQ p i a) (partQ p i b) c := by
  rw [comparison_mem]
  constructor
  · intro hm hscope
    exact (raw_pos_iff _ _ _ _ (h hscope).1 (h hscope).2 _).1 (hm hscope)
  · intro hm hscope
    exact (raw_pos_iff _ _ _ _ (h hscope).1 (h hscope).2 _).2 (hm hscope)

@[simp] private theorem select_fin {n : Nat} (p : Tensor (Data n)) (i : Fin n)
    (j : Fin 6) (k : Fin 2) : select p i.val j k = p (coord i j k) := by simp [select, i.isLt]

@[simp] private theorem partValue_here {n : Nat} (p : Tensor (Data n)) (i : Fin n)
    (j : Fin 6) (k : Fin 2) : partValue p i.val k (.cell j 0) = p (coord i j k) := by
  simp [partValue]

private theorem partValue_next {n : Nat} (p : Tensor (Data n)) (i : Fin n) (h : i.val + 1 < n)
    (j : Fin 6) (k : Fin 2) : partValue p i.val k (.cell j 1) = p (coord ⟨i.val + 1, h⟩ j k) := by
  change select p ((i.val : Int) + (1 : Nat)) j k = _
  rw [← Int.natCast_add]
  exact select_fin p ⟨i.val + 1, h⟩ j k

@[simp] private theorem partQ_here {n : Nat} (p : Tensor (Data n)) (i : Fin n) (j : Fin 6) :
    partQ p i.val (.cell j 0) = fieldQ p i j := by simp [partQ, fieldQ]

@[simp] private theorem partValue_literal_den {n : Nat} (p : Tensor (Data n)) (i : Int) (q : Rat) :
    partValue p i 1 (.literal q) = q.den := rfl

@[simp] private theorem partQ_literal {n : Nat} (p : Tensor (Data n)) (i : Int) (q : Rat) :
    partQ p i (.literal q) = q := by
  change mkRat q.num (Int.ofNat q.den).toNat = q
  simp [Rat.mkRat_self]

private theorem fold_mem {n : Nat} (cs : List (Region (Data n) Tests)) (p : Tensor (Data n)) (i : Int) :
    (cs.foldr Region.inter (nonemptyRun n)).Mem p (index i) ↔
      (∀ r ∈ cs, r.Mem p (index i)) ∧ 0 < n := by
  induction cs with
  | nil => simp [nonemptyRun_mem]
  | cons c cs ih => simp [Region.inter_mem, ih, and_assoc]

/-- Positive widths, consecutive rational cuts, and the specified rectangle for each row. -/
structure Geometry (item : Item) {n : Nat} (cells : Fin n → CellSpec) : Prop where
  nonempty : 0 < n
  lo_eq : ∀ i, i.val = 0 → (cells i).lo = 0
  hi_eq : ∀ i, i.val + 1 = n → (cells i).hi = gmaxQ
  adjacent : ∀ i (h : i.val + 1 < n), (cells i).hi = (cells ⟨i.val + 1, h⟩).lo
  width : ∀ i, (cells i).lo < (cells i).hi
  rect : ∀ i, rectOK item (cells i).rect = true

/-- The ledger must pass each admitted test. -/
def Holds {n : Nat} (item : Item) (p : Tensor (Data n)) : Prop :=
  ∀ x, (certificate item n).premise.Mem p x → (certificate item n).conclusion.Mem p x

private theorem every_index (x : Tuple Tensor Tests) : ∃ i : Int, x = index i := by
  cases x with
  | cons t xs =>
    cases xs
    refine ⟨t coord0, ?_⟩
    have ht : t = fun _ => t coord0 := funext fun _ => congrArg t (Subsingleton.elim _ _)
    exact congrArg (fun t => Tuple.cons t Tuple.nil) ht

private theorem compare_here {n : Nat} (p : Tensor (Data n)) (i : Fin n)
    (hd : ∀ j, 0 < p (coord i j 1)) (scope : At) (check : Check) (a b : Fin 6) :
    (comparison n scope check (.cell a 0) (.cell b 0)).Mem p (index i.val) ↔
      enabled n i.val scope → relation (fieldQ p i a) (fieldQ p i b) check := by
  rw [comparison_mem_q]
  · simp
  · intro _
    simpa using And.intro (hd a) (hd b)

private theorem compare_to_literal {n : Nat} (p : Tensor (Data n)) (i : Fin n)
    (hd : ∀ j, 0 < p (coord i j 1)) (scope : At) (check : Check) (a : Fin 6) (b : Rat) :
    (comparison n scope check (.cell a 0) (.literal b)).Mem p (index i.val) ↔
      enabled n i.val scope → relation (fieldQ p i a) b check := by
  rw [comparison_mem_q]
  · simp
  · intro _
    simpa using And.intro (hd a) (show (0 : Int) < b.den by exact_mod_cast Nat.pos_of_ne_zero b.den_nz)

private theorem compare_from_literal {n : Nat} (p : Tensor (Data n)) (i : Fin n)
    (hd : ∀ j, 0 < p (coord i j 1)) (scope : At) (check : Check) (a : Rat) (b : Fin 6) :
    (comparison n scope check (.literal a) (.cell b 0)).Mem p (index i.val) ↔
      enabled n i.val scope → relation a (fieldQ p i b) check := by
  rw [comparison_mem_q]
  · simp
  · intro _
    simpa using And.intro (show (0 : Int) < a.den by exact_mod_cast Nat.pos_of_ne_zero a.den_nz) (hd b)

private theorem next_enabled {n : Nat} (i : Fin n) : enabled n i.val .next ↔ i.val + 1 < n := by
  change ((i.val : Int) + 1 ≠ n) ↔ _
  have hi := i.isLt
  omega

private theorem compare_next {n : Nat} (p : Tensor (Data n)) (i : Fin n)
    (hd : ∀ i j, 0 < p (coord i j 1)) :
    (comparison n .next .eq (.cell 1 0) (.cell 0 1)).Mem p (index i.val) ↔
      ∀ h : i.val + 1 < n, fieldQ p i 1 = fieldQ p ⟨i.val + 1, h⟩ 0 := by
  rw [comparison_mem_q]
  · constructor
    · intro h hn
      simpa [partQ, fieldQ, partValue_next p i hn, relation] using h ((next_enabled i).2 hn)
    · intro h he
      have hn := (next_enabled i).1 he
      simpa [partQ, fieldQ, partValue_next p i hn, relation] using h hn
  · intro he
    have hn := (next_enabled i).1 he
    simpa [partValue_next p i hn] using And.intro (hd i 1) (hd ⟨i.val + 1, hn⟩ 0)

private theorem checks_at {n : Nat} (item : Item) (p : Tensor (Data n)) (i : Fin n)
    (hd : ∀ i j, 0 < p (coord i j 1)) :
    (∀ r ∈ checks item n, r.Mem p (index i.val)) ↔
      (i.val = 0 → (cellsOf p i).lo = 0) ∧
      (i.val + 1 = n → (cellsOf p i).hi = gmaxQ) ∧
      (∀ h : i.val + 1 < n, (cellsOf p i).hi = (cellsOf p ⟨i.val + 1, h⟩).lo) ∧
      (cellsOf p i).lo < (cellsOf p i).hi ∧ rectOK item (cellsOf p i).rect = true := by
  have hl : ((i.val : Int) + 1 = n) ↔ i.val + 1 = n := by omega
  cases item <;>
    simp only [checks, List.cons_append, List.nil_append, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true, denom_mem, hd i,
      compare_here p i (hd i), compare_to_literal p i (hd i), compare_from_literal p i (hd i),
      compare_next p i hd, enabled, relation, true_implies, cellsOf, rectOK,
      Bool.and_eq_true, and_assoc]
  · cases rectA
    simp [hl]
  · simp only [hl, true_and, Int.ofNat_eq_zero]
    constructor
    · rintro ⟨hl, hh, hn, hw, hx0, hx, hy, hx0', hx1', hy0', hy1'⟩
      exact ⟨hl, hh, hn, hw, decide_eq_true hx0, decide_eq_true hx, decide_eq_true hy,
        decide_eq_true hx0', decide_eq_true hx1', decide_eq_true hy0', decide_eq_true hy1'⟩
    · rintro ⟨hl, hh, hn, hw, hx0, hx, hy, hx0', hx1', hy0', hy1'⟩
      exact ⟨hl, hh, hn, hw, of_decide_eq_true hx0, of_decide_eq_true hx, of_decide_eq_true hy,
        of_decide_eq_true hx0', of_decide_eq_true hx1', of_decide_eq_true hy0', of_decide_eq_true hy1'⟩

attribute [local irreducible] NumericalCertificates.Region.Mem

theorem holds_iff {n : Nat} (item : Item) (p : Tensor (Data n)) :
    Holds item p ↔ (∀ i j, 0 < p (coord i j 1)) ∧ Geometry item (cellsOf p) := by
  have test (i : Int) : (certificate item n).conclusion.Mem p (index i) ↔
      (∀ r ∈ checks item n, r.Mem p (index i)) ∧ 0 < n := fold_mem (checks item n) p i
  constructor
  · intro h
    unfold Holds at h
    have hzero : (0 : Int) < (max 1 n : Nat) :=
      Int.natCast_pos.mpr (Nat.zero_lt_one.trans_le (Nat.le_max_left 1 n))
    have h0 : (certificate item n).premise.Mem p (index 0) :=
      (premise_mem_iff (item := item) p 0).mpr ⟨le_rfl, hzero⟩
    have conclusion0 : (certificate item n).conclusion.Mem p (index 0) := h (index 0) h0
    have npos : 0 < n := ((test 0).mp conclusion0).2
    have row (i : Fin n) : ∀ r ∈ checks item n, r.Mem p (index i.val) := by
      have hi : (i.val : Int) < (max 1 n : Nat) :=
        Int.ofNat_lt.mpr (i.isLt.trans_le (Nat.le_max_right 1 n))
      have hp := (premise_mem_iff (item := item) p i.val).2 ⟨Int.natCast_nonneg _, hi⟩
      exact ((test i.val).1 (h (index i.val) hp)).1
    have inChecks : denominators n ∈ checks item n := by
      cases item <;> exact List.mem_cons_self
    have hd (i : Fin n) : ∀ j, 0 < p (coord i j 1) :=
      (denom_mem p i).1 (row i (denominators n) inChecks)
    have facts := fun i => (checks_at item p i hd).1 (row i)
    exact ⟨hd, ⟨npos, fun i => (facts i).1, fun i => (facts i).2.1, fun i => (facts i).2.2.1,
      fun i => (facts i).2.2.2.1, fun i => (facts i).2.2.2.2⟩⟩
  · rintro ⟨hd, h⟩ x hx
    obtain ⟨i, rfl⟩ := every_index x
    have hi := (premise_mem_iff (item := item) p i).1 hx
    have hn := h.nonempty
    have hlt : i.toNat < n := by
      have hc : (i.toNat : Int) < (n : Int) := by
        rw [Int.toNat_of_nonneg hi.1]
        simpa [max_eq_right (Nat.succ_le_iff.mpr hn)] using hi.2
      exact Int.ofNat_lt.mp hc
    let c : Fin n := ⟨i.toNat, hlt⟩
    have hc : (c.val : Int) = i := Int.toNat_of_nonneg hi.1
    rw [← hc]
    exact (test c.val).2 ⟨(checks_at item p c hd).2
      ⟨h.lo_eq c, h.hi_eq c, h.adjacent c, h.width c, h.rect c⟩, hn⟩

theorem holds_of_geometry {n : Nat} {item : Item} {cells : Fin n → CellSpec}
    (h : Geometry item cells) : Holds item (cellsTensor cells) := by
  apply (holds_iff _ _).2
  refine ⟨?_, ?_⟩
  · intro i j
    let c := cells i
    let q : Rat := ![c.lo, c.hi, c.rect.x0, c.rect.x1, c.rect.y0, c.rect.y1] j
    change (0 : Int) < q.den
    exact_mod_cast Nat.pos_of_ne_zero q.den_nz
  · have hc : cellsOf (cellsTensor cells) = cells := funext (cellsOf_cellsTensor cells)
    simpa [hc] using h

end NonUniqueEuler.Verify.Contract.Cover
