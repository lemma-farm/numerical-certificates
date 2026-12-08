import Auxiliary.RealNodeTables
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.RealNode
open NumericalCertificates
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

private def gram (C : Tensor (Mat n k)) (o : Coord [n,n]) : ℝ :=
  ∑ a : Coord [n,k], ∑ b : Coord [n,k],
    C a * C b * gate (o 0) (a 0) * gate (o 1) (b 0) * gate (a 1) (b 1)

private theorem gram_eval (C : Tensor (Mat n k)) (i j : Fin n) :
    gram C (pairCoord i j) = ∑ l : Fin k, C (pairCoord i l) * C (pairCoord j l) := by
  unfold gram
  simp_rw [sumMatrix]
  change (∑ a : Fin n, ∑ c : Fin k, ∑ b : Fin n, ∑ e : Fin k,
    C (pairCoord a c) * C (pairCoord b e) * gate i a * gate j b * gate c e) = _
  simp [gate_eq, mul_ite, Finset.sum_ite_irrel]

private def remainder (d : NodeTables n pos neg) (o : Coord [n,n]) : ℝ :=
  ∑ a : Coord [n,n], ∑ b : Coord [n,n], ∑ p : Coord [n], ∑ v : Coord [n],
    ∑ g : Coord [n,n], ∑ h : Coord [n,n],
      (d.input a - gate (o 0) (o 1) * (1 - zeroFlag (d.pivots p)) * d.pivotValue v
        - gram d.plusCols g + gram d.minusCols h - d.base b) * gate (o 0) (a 0) * gate (o 1) (a 1)
      * gate (o 0) (b 0) * gate (o 1) (b 1) * gate (o 0) (p 0) * gate (o 0) (v 0)
      * gate (o 0) (g 0) * gate (o 1) (g 1) * gate (o 0) (h 0) * gate (o 1) (h 1)

private theorem pivot_diag (d : NodeTables n pos neg) (i j : Fin n) :
    gate i j * (1 - zeroFlag (d.pivots (vecCoord i))) * d.pivotValue (vecCoord i) =
      if i = j ∧ d.pivot i then d.pivotValue (vecCoord i) else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hp : d.pivots (vecCoord i) = 0 <;> simp [gate_eq, zeroFlag, NodeTables.pivot, hp]
  · simp [gate_eq, hij]

/-- The remainder after removing the pivot diagonal and signed column terms. -/
def NodeTables.remainder (d : NodeTables n pos neg) (i j : Fin n) : ℝ :=
  d.input (pairCoord i j) - (if i = j ∧ d.pivot i then d.pivotValue (vecCoord i) else 0)
    - (∑ c : Fin pos, d.plusCols (pairCoord i c) * d.plusCols (pairCoord j c))
    + (∑ c : Fin neg, d.minusCols (pairCoord i c) * d.minusCols (pairCoord j c))
    - d.base (pairCoord i j)

private theorem remainder_eval (d : NodeTables n pos neg) (i j : Fin n) :
    remainder d (pairCoord i j) = d.remainder i j := by
  unfold remainder NodeTables.remainder
  simp_rw [sumMatrix, sumVector]
  change (∑ ai : Fin n, ∑ aj : Fin n, ∑ bi : Fin n, ∑ bj : Fin n, ∑ pi : Fin n, ∑ vi : Fin n,
    ∑ gi : Fin n, ∑ gj : Fin n, ∑ hi : Fin n, ∑ hj : Fin n,
    (d.input (pairCoord ai aj) - gate i j * (1 - zeroFlag (d.pivots (vecCoord pi))) * d.pivotValue (vecCoord vi)
      - gram d.plusCols (pairCoord gi gj) + gram d.minusCols (pairCoord hi hj) - d.base (pairCoord bi bj))
    * gate i ai * gate j aj * gate i bi * gate j bj * gate i pi * gate i vi * gate i gi * gate j gj
    * gate i hi * gate j hj) = _
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← gate_eq, pivot_diag, gram_eval, gram_eval]

private def rowCost (d : NodeTables n pos neg) (o : Coord [n]) : ℝ :=
  ∑ r : Coord [n,n], ∑ e : Coord [n,n], ∑ f : Coord [n,n], ∑ w : Coord [n],
    (Real.sqrt ((remainder d r)^2) + d.E e + d.F f) / d.weight w * gate (o 0) (r 0)
      * gate (o 0) (e 0) * gate (r 1) (e 1) * gate (o 0) (f 0) * gate (r 1) (f 1) * gate (r 1) (w 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
/-- Evaluation of the weighted row bound on the pivot- and column-adjusted remainder. -/
theorem rowBound_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    (d.eval x ε).get (.next (.next (.next (.next (.next (.next (.next (.next .here)))))))) (vecCoord i) =
      ε + (d.radius (vecCoord i) - d.weight (vecCoord i) * ∑ j : Fin n,
        (|d.remainder i j| + d.E (pairCoord i j) + d.F (pairCoord i j)) / d.weight (vecCoord j)) := by
  classical
  simp only [NodeTables.eval, NodeTables.args, residuals, withInputs, inputRefs, liftRefs, withBound,
    withVars, restrictIndex, scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  change (∑ w : Coord [n], ∑ c : Coord [n], ∑ r : Coord [n], ∑ _ : Coord [],
    (ε + (d.radius r - d.weight w * rowCost d c)) * gate i (w 0) * gate i (c 0) * gate i (r 0)) = _
  simp_rw [sumVector]
  change (∑ w : Fin n, ∑ c : Fin n, ∑ r : Fin n, ∑ _ : Coord [],
    (ε + (d.radius (vecCoord r) - d.weight (vecCoord w) * rowCost d (vecCoord c))) * gate i w * gate i c * gate i r) = _
  have scalar_sum (z : ℝ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp_rw [scalar_sum]
  simp only [gate_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 3
  unfold rowCost
  simp_rw [sumMatrix, sumVector]
  change (∑ ri : Fin n, ∑ rj : Fin n, ∑ ei : Fin n, ∑ ej : Fin n, ∑ fi : Fin n, ∑ fj : Fin n, ∑ w : Fin n,
    (Real.sqrt ((remainder d (pairCoord ri rj))^2) + d.E (pairCoord ei ej) + d.F (pairCoord fi fj)) /
      d.weight (vecCoord w) * gate i ri * gate i ei * gate rj ej * gate i fi * gate rj fj * gate rj w) = _
  simp [gate_eq, mul_ite, Finset.sum_ite_irrel, Real.sqrt_sq_eq_abs, remainder_eval]

end
end AlpogeBuckmaster.Translation.RealNode
