import Certificate.CreditTestForm
import Auxiliary.RealNodeTables
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Matrix
noncomputable section

def decodeTestForm (A : Tensor (Mat tests tests)) : Matrix (Fin tests) (Fin tests) ℝ :=
  frameMatrix A

private def testArgs (A : Tensor (Mat tests tests)) (x : Fin tests → ℝ) (ε : ℝ) :
    Tuple Tensor [Mat tests tests, Vec tests, R0] :=
  .cons A (.cons (fun o => x (o 0)) (.cons (fun _ => ε) .nil))

def PositiveTestFormChecks (A : Tensor (Mat tests tests)) : Prop :=
  ∀ (x : Fin tests → ℝ) (ε : ℝ), 0 < ε →
    allPositive [[tests,tests], []] ((testFormResiduals tests).eval (testArgs A x ε))

private def inverseArgs (A B : Tensor (Mat tests tests)) (ε : ℝ) :
    Tuple Tensor [Mat tests tests, Mat tests tests, R0] :=
  .cons A (.cons B (.cons (fun _ => ε) .nil))

def InverseTestFormChecks (A B : Tensor (Mat tests tests)) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[]] ((inverseResiduals tests).eval (inverseArgs A B ε))

def TestFormChecks (A B : Tensor (Mat tests tests)) : Prop :=
  PositiveTestFormChecks A ∧ InverseTestFormChecks A B

private theorem sumScalar (v : ℝ) : (∑ _ : Coord [], v) = v := by simp [Coord]

private theorem symmetry_eval (A : Tensor (Mat tests tests)) (x : Fin tests → ℝ) (ε : ℝ)
    (i j : Fin tests) :
    ((testFormResiduals tests).eval (testArgs A x ε)).get .here (pairCoord i j) =
      ε - |A (pairCoord i j) - A (pairCoord j i)| := by
  change (∑ a : Coord [tests,tests], ∑ b : Coord [tests,tests], ∑ _ : Coord [],
    (ε - Real.sqrt ((A a - A b)^2)) * gate i (a 0) * gate j (a 1) * gate j (b 0) * gate i (b 1)) = _
  simp_rw [sumScalar, sumMatrix]
  change (∑ a : Fin tests, ∑ b : Fin tests, ∑ c : Fin tests, ∑ d : Fin tests,
    (ε - Real.sqrt ((A (pairCoord a b) - A (pairCoord c d))^2)) * gate i a * gate j b * gate j c * gate i d) = _
  simp [gate_eq, mul_ite, Real.sqrt_sq_eq_abs]

private def vectorSquare (x : Fin tests → ℝ) : ℝ := ∑ i, x i ^ 2

private theorem quadratic_eval (A : Tensor (Mat tests tests)) (x : Fin tests → ℝ) (ε : ℝ) (o : Coord []) :
    ((testFormResiduals tests).eval (testArgs A x ε)).get (.next .here) o =
      x ⬝ᵥ (decodeTestForm A *ᵥ x) + |1 - vectorSquare x| := by
  let q := ∑ u : Coord [tests], ∑ a : Coord [tests,tests], ∑ v : Coord [tests],
    x (u 0) * A a * x (v 0) * gate (u 0) (a 0) * gate (a 1) (v 0)
  let r := ∑ u : Coord [tests], x (u 0)^2
  change q + Real.sqrt ((1 - r)^2) + 0 + 0 = _
  have hr : r = vectorSquare x := sumVector _
  have hq : q = x ⬝ᵥ (decodeTestForm A *ᵥ x) := by
    unfold q
    simp_rw [sumVector, sumMatrix]
    change (∑ i : Fin tests, ∑ a : Fin tests, ∑ b : Fin tests, ∑ j : Fin tests,
      x i * A (pairCoord a b) * x j * gate i a * gate b j) = _
    simp [gate_eq, mul_ite, dotProduct, mulVec, Finset.mul_sum, mul_assoc, decodeTestForm, frameMatrix]
  simp [hq, hr, Real.sqrt_sq_eq_abs]

private theorem inverse_eval (A B : Tensor (Mat tests tests)) (ε : ℝ) (o : Coord []) :
    ((inverseResiduals tests).eval (inverseArgs A B ε)).get .here o =
      ε - ∑ i : Fin tests, ∑ j : Fin tests,
        ((decodeTestForm A * decodeTestForm B) i j - (1 : Matrix (Fin tests) (Fin tests) ℝ) i j)^2 := by
  let prod := ((matmul tests tests tests).eval (.cons A (.cons B .nil))).get .here
  change ε - (∑ u : Coord [tests,tests], (prod u - gate (u 0) (u 1))^2) + 0 + 0 = _
  simp only [add_zero, sumMatrix]
  change ε - (∑ i : Fin tests, ∑ j : Fin tests, (prod (pairCoord i j) - gate i j)^2) = _
  simp [prod, matmul_apply, gate_eq, Matrix.mul_apply, Matrix.one_apply, decodeTestForm, frameMatrix]

private theorem positivity_outputs {out : Tuple Tensor [Mat tests tests, R0]}
    (h : allPositive [[tests,tests], []] out) :
    (∀ u, 0 < out.get .here u) ∧ ∀ o, 0 < out.get (.next .here) o := by
  cases out with | cons symm out =>
  cases out with | cons quad out =>
  exact ⟨h.1, h.2.1⟩

/-- The test form is positive definite whenever its symmetry and unit-vector checks pass. -/
theorem positiveTestForm_posDef {A : Tensor (Mat tests tests)} (h : PositiveTestFormChecks A) :
    (decodeTestForm A).PosDef := by
  let o : Coord [] := fun i => Fin.elim0 i
  have symm : (decodeTestForm A).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
    ext i j
    change A (pairCoord j i) = A (pairCoord i j)
    by_contra different
    let gap := A (pairCoord i j) - A (pairCoord j i)
    have test := (positivity_outputs (h 0 |gap| (abs_pos.mpr (sub_ne_zero.mpr (Ne.symm different))))).1
      (pairCoord i j)
    rw [symmetry_eval] at test
    simp [gap] at test
  apply Matrix.PosDef.of_dotProduct_mulVec_pos symm
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! zero
    exact hx (funext zero)
  have hsq : 0 < vectorSquare x := lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  let a := (Real.sqrt (vectorSquare x))⁻¹
  have ha : a * a * vectorSquare x = 1 := by
    have hroot : Real.sqrt (vectorSquare x) ≠ 0 := (Real.sqrt_pos.mpr hsq).ne'
    unfold a
    conv_lhs => arg 2; rw [← Real.mul_self_sqrt hsq.le]
    field_simp
  let y : Fin tests → ℝ := a • x
  have hy : vectorSquare y = 1 := by
    rw [← ha]
    unfold vectorSquare y
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have strict := (positivity_outputs (h y 1 zero_lt_one)).2 o
  rw [quadratic_eval, hy, sub_self, abs_zero, add_zero] at strict
  have scale : y ⬝ᵥ (decodeTestForm A *ᵥ y) = a * a * (x ⬝ᵥ (decodeTestForm A *ᵥ x)) := by
    simp [y, mulVec_smul, smul_dotProduct, dotProduct_smul, mul_assoc]
  rw [scale] at strict
  have positive : 0 < x ⬝ᵥ (decodeTestForm A *ᵥ x) :=
    pos_of_mul_pos_right strict (mul_self_nonneg a)
  simpa only [star_trivial] using positive

theorem testForm_posDef {A B : Tensor (Mat tests tests)} (h : TestFormChecks A B) :
    (decodeTestForm A).PosDef :=
  positiveTestForm_posDef h.1

/-- A single candidate that passes at every positive slack is the exact matrix inverse. -/
theorem inverse_eq {A B : Tensor (Mat tests tests)} (h : TestFormChecks A B) :
    decodeTestForm B = (decodeTestForm A)⁻¹ := by
  let D := decodeTestForm A * decodeTestForm B - 1
  let err := ∑ i : Fin tests, ∑ j : Fin tests, (D i j)^2
  have hnonneg : 0 ≤ err := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg (D i j)
  have hzero : err = 0 := by
    by_contra different
    let o : Coord [] := fun i => Fin.elim0 i
    have positive := (h.2 err (lt_of_le_of_ne hnonneg (Ne.symm different))).1 o
    change 0 < ((inverseResiduals tests).eval (inverseArgs A B err)).get .here o at positive
    rw [inverse_eval] at positive
    change 0 < err - err at positive
    simp at positive
  symm
  apply Matrix.inv_eq_right_inv
  ext i j
  have row : (∑ l : Fin tests, (D i l)^2) ≤ err := Finset.single_le_sum
    (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg (D k l)) (Finset.mem_univ i)
  have entry : (D i j)^2 ≤ ∑ l : Fin tests, (D i l)^2 :=
    Finset.single_le_sum (fun l _ => sq_nonneg (D i l)) (Finset.mem_univ j)
  have hentry : D i j = 0 := by nlinarith [entry.trans (row.trans_eq hzero)]
  exact sub_eq_zero.mp hentry

end
end AlpogeBuckmaster.Translation.CreditPatch
