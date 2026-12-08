import Batteries.Tactic.OpenPrivate
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.RealNode
open NumericalCertificates
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private symmetry nonnegative from Certificate.RealNode
noncomputable section
set_option maxHeartbeats 1500000

local macro "unpack_node_output" : tactic => `(tactic|
  simp only [NodeTables.eval, NodeTables.args, residuals, symmetry, nonnegative, withInputs, inputRefs,
    liftRefs, withBound, withVars, restrictIndex, scalarSlot, TensorMap.eval, selectTensors, Tuple.get])

private theorem symmetry_eval (A : Tensor (Mat n n)) (ε : ℝ) (i j : Fin n) :
    (∑ a : Coord [n,n], ∑ b : Coord [n,n], ∑ _ : Coord [],
      (ε - Real.sqrt ((A a - A b)^2)) * gate i (a 0) * gate j (a 1) *
        gate j (b 0) * gate i (b 1)) = ε - |A (pairCoord i j) - A (pairCoord j i)| := by
  simp_rw [sumMatrix]
  change (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ _ : Coord [],
    (ε - Real.sqrt ((A (pairCoord a b) - A (pairCoord c d))^2)) * gate i a * gate j b *
      gate j c * gate i d) = _
  simp [Coord, gate_eq, Real.sqrt_sq_eq_abs, mul_ite, Finset.sum_ite_irrel]

private theorem nonnegative_eval (A : Tensor (Mat n n)) (ε : ℝ) (i j : Fin n) :
    (∑ a : Coord [n,n], ∑ _ : Coord [], (ε + A a) * gate i (a 0) * gate j (a 1)) =
      ε + A (pairCoord i j) := by
  rw [sumMatrix]
  change (∑ a : Fin n, ∑ b : Fin n, ∑ _ : Coord [], (ε + A (pairCoord a b)) * gate i a *
    gate j b) = _
  simp [Coord, gate_eq, mul_ite, Finset.sum_ite_irrel]

theorem inputSymm_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    (d.eval x ε).get (.next .here) (pairCoord i j) =
      ε - |d.input (pairCoord i j) - d.input (pairCoord j i)| := by
  unpack_node_output
  exact symmetry_eval d.input ε i j

theorem baseSymm_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    (d.eval x ε).get (.next (.next .here)) (pairCoord i j) =
      ε - |d.base (pairCoord i j) - d.base (pairCoord j i)| := by
  unpack_node_output
  exact symmetry_eval d.base ε i j

theorem weight_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    (d.eval x ε).get (.next (.next (.next .here))) (vecCoord i) = d.weight (vecCoord i) := by
  unpack_node_output

theorem E_nonneg_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    (d.eval x ε).get (.next (.next (.next (.next .here)))) (pairCoord i j) =
      ε + d.E (pairCoord i j) := by
  unpack_node_output
  exact nonnegative_eval d.E ε i j

theorem E_symm_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    (d.eval x ε).get (.next (.next (.next (.next (.next .here))))) (pairCoord i j) =
      ε - |d.E (pairCoord i j) - d.E (pairCoord j i)| := by
  unpack_node_output
  exact symmetry_eval d.E ε i j

theorem F_nonneg_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    (d.eval x ε).get (.next (.next (.next (.next (.next (.next .here)))))) (pairCoord i j) =
      ε + d.F (pairCoord i j) := by
  unpack_node_output
  exact nonnegative_eval d.F ε i j

theorem F_symm_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i j : Fin n) :
    (d.eval x ε).get (.next (.next (.next (.next (.next (.next (.next .here))))))) (pairCoord i j) =
      ε - |d.F (pairCoord i j) - d.F (pairCoord j i)| := by
  unpack_node_output
  exact symmetry_eval d.F ε i j

theorem slackLe_eval (d : NodeTables n pos neg) (x : Fin n → ℝ) (ε : ℝ) (i : Fin n)
    (hi : d.pivot i) :
    (d.eval x ε).get (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next .here))))))))))
      (vecCoord i) = ε + (d.pivotValue (vecCoord i) - d.radius (vecCoord i) - d.treeSlack (vecCoord i)) := by
  unpack_node_output
  change (∑ s : Coord [n], ∑ v : Coord [n], ∑ r : Coord [n], ∑ p : Coord [n], ∑ _ : Coord [],
    (ε + (1 - zeroFlag (d.pivots p)) * (d.pivotValue v - d.radius r - d.treeSlack s)) *
      gate i (s 0) * gate i (v 0) * gate i (r 0) * gate i (p 0)) = _
  simp_rw [sumVector]
  change (∑ s : Fin n, ∑ v : Fin n, ∑ r : Fin n, ∑ p : Fin n, ∑ _ : Coord [],
    (ε + (1 - zeroFlag (d.pivots (vecCoord p))) *
      (d.pivotValue (vecCoord v) - d.radius (vecCoord r) - d.treeSlack (vecCoord s))) *
        gate i s * gate i v * gate i r * gate i p) = _
  have hp : d.pivots (vecCoord i) ≠ 0 := hi
  simp [Coord, gate_eq, mul_ite, Finset.sum_ite_irrel, zeroFlag, hp]

end
end AlpogeBuckmaster.Translation.RealNode
