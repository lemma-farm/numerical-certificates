import Certificate.ComplexEnclosure
import Auxiliary.RealNodeSigns
import Auxiliary.ComplexEnclosureRows

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open private withInputs inputRefs liftRefs withBound withVars restrictIndex scalarSlot from NumericalCertificates.DSL
open private symmetry nonnegative from Certificate.RealNode
open private hermitian conj from Certificate.ComplexNode
open private symmetry_eval nonnegative_eval from Auxiliary.RealNodeSigns
noncomputable section

def errorArgs (E F : Tensor (Mat n n)) (ε : ℝ) :
    Tuple Tensor [Mat n n, Mat n n, R0] :=
  .cons E (.cons F (.cons (fun _ => ε) .nil))

/-- Both margins for each real error matrix must hold for every positive slack. -/
def ErrorChecks (E F : Tensor (Mat n n)) : Prop :=
  ∀ ε : ℝ, 0 < ε → allPositive [[n,n],[n,n],[n,n],[n,n]] ((errorChecks n).eval (errorArgs E F ε))

local macro "unpack_error_output" : tactic => `(tactic|
  simp only [errorChecks, errorArgs, symmetry, nonnegative, withInputs, inputRefs, liftRefs, withBound,
    TensorMap.eval, selectTensors, Tuple.get])

theorem inputError_nonneg_eval (E F : Tensor (Mat n n)) (ε : ℝ) (i j : Fin n) :
    ((errorChecks n).eval (errorArgs E F ε)).get .here (pairCoord i j) =
      ε + E (pairCoord i j) := by
  unpack_error_output
  exact nonnegative_eval E ε i j

theorem inputError_symm_eval (E F : Tensor (Mat n n)) (ε : ℝ) (i j : Fin n) :
    ((errorChecks n).eval (errorArgs E F ε)).get (.next .here) (pairCoord i j) =
      ε - |E (pairCoord i j) - E (pairCoord j i)| := by
  unpack_error_output
  exact symmetry_eval E ε i j

theorem frontError_nonneg_eval (E F : Tensor (Mat n n)) (ε : ℝ) (i j : Fin n) :
    ((errorChecks n).eval (errorArgs E F ε)).get (.next (.next .here)) (pairCoord i j) =
      ε + F (pairCoord i j) := by
  unpack_error_output
  exact nonnegative_eval F ε i j

theorem frontError_symm_eval (E F : Tensor (Mat n n)) (ε : ℝ) (i j : Fin n) :
    ((errorChecks n).eval (errorArgs E F ε)).get (.next (.next (.next .here))) (pairCoord i j) =
      ε - |F (pairCoord i j) - F (pairCoord j i)| := by
  unpack_error_output
  exact symmetry_eval F ε i j

private theorem hermitian_eval (A : Tensor (CMat n n)) (ε : ℝ) (i j : Fin n) :
    (∑ a : Coord [n,n], ∑ b : Coord [n,n], ∑ _ : Coord [],
      (ε - Real.sqrt (((A a - star (A b)).re)^2 + ((A a - star (A b)).im)^2)) *
        RealNode.gate i (a 0) * RealNode.gate j (a 1) * RealNode.gate j (b 0) * RealNode.gate i (b 1)) =
      ε - ‖A (pairCoord i j) - star (A (pairCoord j i))‖ := by
  simp_rw [sumMatrix]
  change (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, ∑ _ : Coord [],
    (ε - Real.sqrt (((A (pairCoord a b) - star (A (pairCoord c d))).re)^2 +
        ((A (pairCoord a b) - star (A (pairCoord c d))).im)^2)) *
      RealNode.gate i a * RealNode.gate j b * RealNode.gate j c * RealNode.gate i d) = _
  simp [Coord, RealNode.gate_eq, mul_ite, Finset.sum_ite_irrel, Complex.norm_def, Complex.normSq_apply, sq]

local macro "unpack_rows_output" : tactic => `(tactic|
  simp only [RowsTables.eval, RowsTables.args, rows, hermitian, conj, withInputs, inputRefs, liftRefs,
    withBound, withVars, restrictIndex, scalarSlot, TensorMap.eval, selectTensors, Tuple.get])

theorem rowsWeight_eval (d : RowsTables n pos neg) (ε : ℝ) (i : Fin n) :
    (d.eval ε).get .here (vecCoord i) = d.weight (vecCoord i) := by
  unpack_rows_output

theorem inputHermitian_eval (d : RowsTables n pos neg) (ε : ℝ) (i j : Fin n) :
    (d.eval ε).get (.next .here) (pairCoord i j) =
      ε - ‖d.input (pairCoord i j) - star (d.input (pairCoord j i))‖ := by
  unpack_rows_output
  exact hermitian_eval d.input ε i j

theorem baseHermitian_eval (d : RowsTables n pos neg) (ε : ℝ) (i j : Fin n) :
    (d.eval ε).get (.next (.next .here)) (pairCoord i j) =
      ε - ‖d.base (pairCoord i j) - star (d.base (pairCoord j i))‖ := by
  unpack_rows_output
  exact hermitian_eval d.base ε i j

end
end AlpogeBuckmaster.Translation.ComplexNode
