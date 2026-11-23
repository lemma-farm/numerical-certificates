import Batteries.Tactic.OpenPrivate
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode CoordinateEvaluation
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private sumPositions lookup from NumericalCertificates.Real
open private conj from Certificate.ComplexNode
noncomputable section

structure ComplexFormTables (n width : Nat) where
  coords : Tensor (CMat n width)
  input : Tensor (CMat n n)
  base : Tensor (CMat n n)
  pivot : Tensor (Flags n)
  radius : Tensor (Vec n)
  E : Tensor (Mat n n)
  F : Tensor (Mat n n)
  assembled : Tensor (Mat width width)
  front : Tensor (Mat width width)
  factor : ℝ

def ComplexFormTables.args (d : ComplexFormTables n width) (x : Fin width → ℝ) (ε : ℝ) :
    Tuple Tensor [CMat n width, CMat n n, CMat n n, Flags n, Vec n, Mat n n, Mat n n,
      Mat width width, Mat width width, R0, Vec width, R0] :=
  .cons d.coords (.cons d.input (.cons d.base (.cons d.pivot (.cons d.radius
    (.cons d.E (.cons d.F (.cons d.assembled (.cons d.front (.cons (fun _ => d.factor)
      (.cons (fun u => x (u 0)) (.cons (fun _ => ε) .nil)))))))))))

def ComplexFormTables.eval (d : ComplexFormTables n width) (x : Fin width → ℝ) (ε : ℝ) :
    Tuple Tensor [R0, R0, R0] :=
  (forms n width).eval (d.args x ε)

/-- Both forms are tested on every real vector, with arbitrarily small positive slack. -/
def ComplexFormChecks (d : ComplexFormTables n width) : Prop :=
  ∀ x ε, 0 < ε → allPositive [[], [], []] (d.eval x ε)

def ComplexFormTables.project (d : ComplexFormTables n width) (x : Fin width → ℝ)
    (i : Fin n) : ℂ :=
  ∑ k, d.coords (pairCoord i k) * (x k : ℂ)

def tableQuad (M : Tensor (Mat n n)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M (pairCoord i j) * x j

def complexQuad (M : Fin n → Fin n → ℂ) (y : Fin n → ℂ) : ℝ :=
  ∑ i, ∑ j, (star (y i) * M i j * y j).re

def ComplexFormTables.adjustedBase (d : ComplexFormTables n width) (i j : Fin n) : ℂ :=
  d.base (pairCoord i j) - ((if i = j ∧ d.pivot (vecCoord i) = 0 then
    d.radius (vecCoord i) else 0 : ℝ) : ℂ)

private theorem gate_complex (i j : Fin n) :
    ((gate i j : ℝ) : ℂ) = if i = j then 1 else 0 := by
  simp [gate_cast, apply_ite]

private theorem zeroFlag_cast (p : ℤ) :
    (delta p : ℝ) = if p = 0 then 1 else 0 := by
  simp [delta, apply_ite]

private theorem projectedNorm (z : ℂ) : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
  simp only [Complex.norm_def, Complex.normSq_apply, sq]

private def projectRaw (d : ComplexFormTables n width) (x : Fin width → ℝ) (u : Coord [n]) : ℂ :=
  ∑ a : Coord [n,width], ∑ b : Coord [width], d.coords a * (x (b 0) : ℂ) *
    ((gate (u 0) (a 0) : ℝ) : ℂ) * ((gate (a 1) (b 0) : ℝ) : ℂ)

private theorem projectRaw_eval (d : ComplexFormTables n width) (x : Fin width → ℝ)
    (i : Fin n) : projectRaw d x (vecCoord i) = d.project x i := by
  unfold projectRaw ComplexFormTables.project
  simp_rw [sumMatrix, sumVector]
  change (∑ j : Fin n, ∑ k : Fin width, ∑ l : Fin width,
    d.coords (pairCoord j k) * (x l : ℂ) * ((gate i j : ℝ) : ℂ) *
      ((gate k l : ℝ) : ℂ)) = _
  simp only [gate_complex, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Finset.sum_comm]
  simp

private def realQuadRaw (M : Tensor (Mat n n)) (x : Fin n → ℝ) : ℝ :=
  ∑ u : Coord [n], ∑ a : Coord [n,n], ∑ v : Coord [n],
    x (u 0) * M a * x (v 0) * (gate (u 0) (a 0) : ℝ) * (gate (a 1) (v 0) : ℝ)

private theorem realQuadRaw_eval (M : Tensor (Mat n n)) (x : Fin n → ℝ) :
    realQuadRaw M x = tableQuad M x := by
  unfold realQuadRaw tableQuad
  simp_rw [sumVector, sumMatrix]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    x i * M (pairCoord j k) * x l * (gate i j : ℝ) * (gate k l : ℝ)) = _
  simp [gate_cast, mul_ite, Finset.sum_ite_irrel]

private def inputRaw (d : ComplexFormTables n width) (x : Fin width → ℝ) : ℝ :=
  ∑ u : Coord [n], ∑ v : Coord [n], ∑ a : Coord [n,n], ∑ b : Coord [n,n],
    (Real.sqrt ((projectRaw d x u).re ^ 2 + (projectRaw d x u).im ^ 2) * d.E b *
      Real.sqrt ((projectRaw d x v).re ^ 2 + (projectRaw d x v).im ^ 2) -
      (star (projectRaw d x u) * d.input a * projectRaw d x v).re) *
      (gate (u 0) (a 0) : ℝ) * (gate (v 0) (a 1) : ℝ) *
      (gate (u 0) (b 0) : ℝ) * (gate (v 0) (b 1) : ℝ)

private theorem inputRaw_eval (d : ComplexFormTables n width) (x : Fin width → ℝ) :
    inputRaw d x =
      tableQuad d.E (fun i => ‖d.project x i‖) -
        complexQuad (fun i j => d.input (pairCoord i j)) (d.project x) := by
  unfold inputRaw tableQuad complexQuad
  simp_rw [projectedNorm, sumVector, sumMatrix, projectRaw_eval]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ k : Fin n,
    (‖d.project x i‖ * d.E (pairCoord c k) * ‖d.project x j‖ -
      (star (d.project x i) * d.input (pairCoord a b) * d.project x j).re) *
      (gate i a : ℝ) * (gate j b : ℝ) * (gate i c : ℝ) * (gate j k : ℝ)) = _
  simp [gate_cast, mul_ite, Finset.sum_sub_distrib]

private def frontRaw (d : ComplexFormTables n width) (x : Fin width → ℝ) : ℝ :=
  ∑ u : Coord [n], ∑ v : Coord [n], ∑ a : Coord [n,n], ∑ b : Coord [n,n],
    ∑ p : Coord [n], ∑ r : Coord [n],
      ((star (projectRaw d x u) *
          (d.base a - (((gate (u 0) (v 0) : ℝ) * (delta (d.pivot p) : ℝ) * d.radius r : ℝ) : ℂ)) *
          projectRaw d x v).re +
        Real.sqrt ((projectRaw d x u).re ^ 2 + (projectRaw d x u).im ^ 2) * d.F b *
          Real.sqrt ((projectRaw d x v).re ^ 2 + (projectRaw d x v).im ^ 2)) *
        (gate (u 0) (a 0) : ℝ) * (gate (v 0) (a 1) : ℝ) *
        (gate (u 0) (b 0) : ℝ) * (gate (v 0) (b 1) : ℝ) *
        (gate (u 0) (p 0) : ℝ) * (gate (u 0) (r 0) : ℝ)

private theorem adjustment_eval (d : ComplexFormTables n width) (i j : Fin n) :
    (gate i j : ℝ) * (delta (d.pivot (vecCoord i)) : ℝ) * d.radius (vecCoord i) =
      if i = j ∧ d.pivot (vecCoord i) = 0 then d.radius (vecCoord i) else 0 := by
  by_cases hij : i = j <;> by_cases hp : d.pivot (vecCoord i) = 0 <;>
    simp [gate_cast, zeroFlag_cast, hij, hp]

private theorem frontRaw_eval (d : ComplexFormTables n width) (x : Fin width → ℝ) :
    frontRaw d x =
      complexQuad d.adjustedBase (d.project x) + tableQuad d.F (fun i => ‖d.project x i‖) := by
  unfold frontRaw complexQuad tableQuad
  simp_rw [projectedNorm, sumVector, sumMatrix, projectRaw_eval]
  change (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ k : Fin n,
    ∑ p : Fin n, ∑ r : Fin n,
      ((star (d.project x i) * (d.base (pairCoord a b) -
          (((gate i j : ℝ) * (delta (d.pivot (vecCoord p)) : ℝ) * d.radius (vecCoord r) : ℝ) : ℂ)) *
          d.project x j).re +
        ‖d.project x i‖ * d.F (pairCoord c k) * ‖d.project x j‖) *
        (gate i a : ℝ) * (gate j b : ℝ) * (gate i c : ℝ) * (gate j k : ℝ) *
        (gate i p : ℝ) * (gate i r : ℝ)) = _
  have select (a b : Fin n) (t : ℝ) : t * (gate a b : ℝ) = if a = b then t else 0 := by
    simp [gate_cast, mul_ite]
  simp only [select, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [ComplexFormTables.adjustedBase, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [adjustment_eval]

local macro "unpack_forms" : tactic =>
  `(tactic| simp only [ComplexFormTables.eval, ComplexFormTables.args, forms, withInputs, inputRefs,
    liftRefs, withBound, withVars, restrictIndex, scalarSlot, ↓TensorMap.eval, ↓Step.eval,
    ↓selectTensors, ↓Tuple.get, ↓sumPositions, ↓lookup, Expr.eval, Expr.magnitude, indexEq,
    Expr.fromInteger, isZero, conj, HAdd.hAdd, HSub.hSub, HMul.hMul, HPow.hPow,
    Add.add, Sub.sub, Mul.mul, Neg.neg])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem complexInputLower_eval (d : ComplexFormTables n width) (x : Fin width → ℝ) (ε : ℝ)
    (o : Coord []) : (d.eval x ε).get .here o =
      tableQuad d.assembled x + d.factor * (tableQuad d.E (fun i => ‖d.project x i‖) -
        complexQuad (fun i j => d.input (pairCoord i j)) (d.project x)) + ε := by
  unpack_forms
  simp only [sum_scalar]
  change realQuadRaw d.assembled x + d.factor * inputRaw d x + ε = _
  rw [realQuadRaw_eval, inputRaw_eval]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem complexFrontUpper_eval (d : ComplexFormTables n width) (x : Fin width → ℝ) (ε : ℝ)
    (o : Coord []) : (d.eval x ε).get (.next .here) o =
      d.factor * (complexQuad d.adjustedBase (d.project x) +
        tableQuad d.F (fun i => ‖d.project x i‖)) - tableQuad d.front x + ε := by
  unpack_forms
  simp only [sum_scalar]
  change d.factor * frontRaw d x - realQuadRaw d.front x + ε = _
  rw [realQuadRaw_eval, frontRaw_eval]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem complexFactor_eval (d : ComplexFormTables n width) (x : Fin width → ℝ) (ε : ℝ)
    (o : Coord []) : (d.eval x ε).get (.next (.next .here)) o = d.factor + ε := by
  unpack_forms
  simp only [sum_scalar]

theorem complexForms_positive (out : Tuple Tensor [R0, R0, R0]) :
    allPositive [[], [], []] out ↔ (∀ u, 0 < out.get .here u) ∧
      (∀ u, 0 < out.get (.next .here) u) ∧ (∀ u, 0 < out.get (.next (.next .here)) u) := by
  cases out with | cons lower out =>
  cases out with | cons upper out =>
  cases out with | cons factor out =>
  cases out
  simp [allPositive, Tuple.get]

end
end AlpogeBuckmaster.Translation.ComplexNode
