import Batteries.Tactic.OpenPrivate
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.RealNode
open NumericalCertificates
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
noncomputable section

private theorem mul_gate (v : ℝ) (i j : Fin n) : v * gate i j = if i = j then v else 0 := by
  simp [gate_eq, mul_ite]

private theorem sumScalar (v : ℝ) : (∑ _ : Coord [], v) = v := by simp [Coord]

private theorem notPivotDiagonal (d : NodeTables n pos neg) (i j : Fin n) :
    gate i j * zeroFlag (d.pivots (vecCoord i)) * d.radius (vecCoord i) =
      if i = j ∧ ¬d.pivot i then d.radius (vecCoord i) else 0 := by
  by_cases h : i = j <;> by_cases hp : d.pivots (vecCoord i) = 0 <;>
    simp [gate_eq, zeroFlag, NodeTables.pivot, h, hp]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem inputLower_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (o : Coord []) :
    (d.eval x ε).get .here o = ε + ∑ i : Fin n, ∑ j : Fin n,
      (x i * (d.assembled (pairCoord i j) - d.input (pairCoord i j)) * x j +
        |x i| * d.E (pairCoord i j) * |x j|) := by
  simp only [NodeTables.eval, NodeTables.args, residuals, withInputs, inputRefs, liftRefs, withBound,
    withVars, restrictIndex, scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  change (∑ _ : Coord [], ∑ _ : Coord [], (ε +
    (∑ u : Coord [n], ∑ v : Coord [n], ∑ a : Coord [n,n], ∑ b : Coord [n,n], ∑ e : Coord [n,n],
      (x (u 0) * (d.assembled a - d.input b) * x (v 0) +
        Real.sqrt ((x (u 0))^2) * d.E e * Real.sqrt ((x (v 0))^2)) *
      gate (u 0) (a 0) * gate (v 0) (a 1) * gate (u 0) (b 0) * gate (v 0) (b 1) *
      gate (u 0) (e 0) * gate (v 0) (e 1)))) = _
  simp_rw [sumScalar, sumVector, sumMatrix]
  change ε + (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    ∑ c : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      (x i * (d.assembled (pairCoord a b) - d.input (pairCoord c k)) * x j +
        Real.sqrt ((x i)^2) * d.E (pairCoord l m) * Real.sqrt ((x j)^2)) *
      gate i a * gate j b * gate i c * gate j k * gate i l * gate j m) = _
  simp [mul_gate, Real.sqrt_sq_eq_abs, Finset.sum_ite_irrel]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem frontUpper_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (o : Coord []) :
    (d.eval x ε).get (.next (.next (.next (.next (.next (.next (.next (.next (.next .here))))))))) o =
      ε + ∑ i : Fin n, ∑ j : Fin n,
        (x i * (d.base (pairCoord i j) - (if i = j ∧ ¬d.pivot i then d.radius (vecCoord i) else 0) -
          d.front (pairCoord i j)) * x j + |x i| * d.F (pairCoord i j) * |x j|) := by
  simp only [NodeTables.eval, NodeTables.args, residuals, withInputs, inputRefs, liftRefs, withBound,
    withVars, restrictIndex, scalarSlot, TensorMap.eval, selectTensors, Tuple.get]
  change (∑ _ : Coord [], ∑ _ : Coord [], (ε +
    (∑ u : Coord [n], ∑ v : Coord [n], ∑ b : Coord [n,n], ∑ t : Coord [n,n],
      ∑ p : Coord [n], ∑ r : Coord [n], ∑ f : Coord [n,n],
      (x (u 0) * (d.base b - gate (u 0) (v 0) * zeroFlag (d.pivots p) * d.radius r - d.front t) *
        x (v 0) + Real.sqrt ((x (u 0))^2) * d.F f * Real.sqrt ((x (v 0))^2)) *
      gate (u 0) (b 0) * gate (v 0) (b 1) * gate (u 0) (t 0) * gate (v 0) (t 1) *
      gate (u 0) (p 0) * gate (u 0) (r 0) * gate (u 0) (f 0) * gate (v 0) (f 1)))) = _
  simp_rw [sumScalar, sumVector, sumMatrix]
  change ε + (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n,
    ∑ c : Fin n, ∑ k : Fin n, ∑ p : Fin n, ∑ r : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      (x i * (d.base (pairCoord a b) - gate i j * zeroFlag (d.pivots (vecCoord p)) *
        d.radius (vecCoord r) - d.front (pairCoord c k)) * x j +
        Real.sqrt ((x i)^2) * d.F (pairCoord l m) * Real.sqrt ((x j)^2)) *
      gate i a * gate j b * gate i c * gate j k * gate i p * gate i r * gate i l * gate j m) = _
  simp [mul_gate, Real.sqrt_sq_eq_abs, Finset.sum_ite_irrel]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [notPivotDiagonal d i j]

end
end AlpogeBuckmaster.Translation.RealNode
