import Translation.CellReductionPivotArithmetic
import Translation.EnergyLeafBasis

namespace AlpogeBuckmaster.Translation.CellReductionPivot
open NumericalCertificates RealNode Polynomial MeasureTheory
open CellReductionCredit (ScalarMap scalarAt constant)
open EnergyLeaf
noncomputable section

/-- The monomial coefficients are scalar programs on the shared tensor. -/
abbrev Poly (P : TensorTy) := List (ℕ × ScalarMap P)

namespace Poly

def single (degree : ℕ) (coefficient : ScalarMap P) : Poly P := [(degree,coefficient)]

def decode (p : Poly P) (w : Tensor P) : Polynomial ℝ :=
  (p.map fun m => monomial m.1 (scalarAt m.2 w)).sum

@[simp] theorem decode_nil (w : Tensor P) : decode [] w = 0 := rfl

@[simp] theorem decode_cons (m : ℕ × ScalarMap P) (p : Poly P) (w : Tensor P) :
    decode (m :: p) w = monomial m.1 (scalarAt m.2 w) + decode p w := rfl

@[simp] theorem decode_single (i : ℕ) (a : ScalarMap P) (w : Tensor P) :
    decode (single i a) w = monomial i (scalarAt a w) := by simp [single]

@[simp] theorem decode_append (p q : Poly P) (w : Tensor P) :
    decode (p ++ q) w = decode p w + decode q w := by simp [decode]

def mulTerm (m : ℕ × ScalarMap P) (p : Poly P) : Poly P :=
  p.map fun n => (m.1+n.1, binary .mul m.2 n.2)

def mul (p q : Poly P) : Poly P := p.flatMap (mulTerm · q)

@[simp] theorem decode_mulTerm (m : ℕ × ScalarMap P) (p : Poly P) (w : Tensor P) :
    (mulTerm m p).decode w = monomial m.1 (scalarAt m.2 w) * p.decode w := by
  induction p with
  | nil => simp [mulTerm]
  | cons n l ih =>
    simp only [mulTerm, List.map_cons, decode_cons, binary_eval, Arithmetic.scalar, mul_add,
      monomial_mul_monomial]
    rw [← ih]
    rfl

@[simp] theorem decode_mul (p q : Poly P) (w : Tensor P) :
    (mul p q).decode w = p.decode w * q.decode w := by
  induction p with
  | nil => simp [mul]
  | cons m p ih =>
    change ((mulTerm m q) ++ mul p q).decode w = _
    simp [ih, add_mul]

def neg (p : Poly P) : Poly P :=
  p.map (fun m => (m.1, binary .sub (constant 0) m.2))

@[simp] theorem decode_neg (p : Poly P) (w : Tensor P) :
    p.neg.decode w = -p.decode w := by
  induction p with
  | nil => simp [neg]
  | cons m p ih =>
    change decode ((m.1, binary .sub (constant 0) m.2) :: neg p) w = _
    simp only [decode_cons, binary_eval, Arithmetic.scalar, CellReductionCredit.constant_eval,
      Int.cast_zero, zero_sub, monomial_neg, neg_add_rev, ih]
    ring

def differentiate (p : Poly P) : Poly P :=
  p.map (fun m => (m.1-1, binary .mul m.2 (constant m.1)))

@[simp] theorem decode_derivative (p : Poly P) (w : Tensor P) :
    p.differentiate.decode w = (p.decode w).derivative := by
  induction p with
  | nil => simp [differentiate]
  | cons m p ih =>
    change decode ((m.1-1, binary .mul m.2 (constant m.1)) :: differentiate p) w = _
    simp [Polynomial.derivative_monomial, ih, Arithmetic.scalar, mul_comm]

def evaluate (p : Poly P) (x : ScalarMap P) : ScalarMap P :=
  finiteSum (p.map fun m => binary .mul m.2 (power x m.1))

@[simp] theorem evaluate_eq (p : Poly P) (x : ScalarMap P) (w : Tensor P) :
    scalarAt (p.evaluate x) w = (p.decode w).eval (scalarAt x w) := by
  induction p with
  | nil => simp [evaluate]
  | cons m p ih =>
    change scalarAt (binary .add (binary .mul m.2 (power x m.1)) (evaluate p x)) w = _
    simp [Arithmetic.scalar, ih]

def moment (p : Poly P) (a b : ScalarMap P) : ScalarMap P :=
  finiteSum (p.map fun m =>
    binary .mul m.2 (binary .div (binary .sub (power b (m.1+1)) (power a (m.1+1))) (constant (m.1+1))))

private theorem moment_add {a b : ℝ} (hab : a ≤ b) (p q : Polynomial ℝ) :
    polyMoment a b (p+q) = polyMoment a b p + polyMoment a b q := by
  simp only [← integral_Icc_eval hab, eval_add]
  apply integral_add
  · exact p.continuousOn.integrableOn_compact isCompact_Icc
  · exact q.continuousOn.integrableOn_compact isCompact_Icc

private theorem moment_monomial {a b : ℝ} (hab : a ≤ b) (j : ℕ) (c : ℝ) :
    polyMoment a b (monomial j c) = c * powerMoment a b j := by
  rw [← integral_Icc_eval hab]
  simp_rw [eval_monomial]
  rw [integral_const_mul, integral_Icc_pow hab]

theorem moment_eq (p : Poly P) (a b : ScalarMap P) (w : Tensor P)
    (hab : scalarAt a w ≤ scalarAt b w) :
    scalarAt (p.moment a b) w = polyMoment (scalarAt a w) (scalarAt b w) (p.decode w) := by
  induction p with
  | nil => simp [moment, polyMoment]
  | cons m p ih =>
    rw [decode_cons, moment_add hab, moment_monomial hab, ← ih]
    change scalarAt (binary .add _ (moment p a b)) w = _
    simp [Arithmetic.scalar, powerMoment]

def basis (s : TensorMap [P] [Mat q q]) (j : ℕ) : Poly P :=
  List.ofFn fun i : Fin (j+1) => (i.val,
    if h : j < q ∧ i.val < q then entry s ⟨j,h.1⟩ ⟨i.val,h.2⟩ else constant 0)

theorem basis_eq (s : TensorMap [P] [Mat q q]) (w : Tensor P) (j : ℕ) :
    (basis s j).decode w = ∑ i ∈ Finset.range (j+1),
      monomial i (basisCoefficient ((s.eval (.cons w .nil)).get .here) j i) := by
  simp only [basis, decode, List.map_ofFn, List.sum_ofFn, Function.comp_apply,
    ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : j < q ∧ i.val < q <;> simp [basisCoefficient, h]

end Poly
end
end AlpogeBuckmaster.Translation.CellReductionPivot
