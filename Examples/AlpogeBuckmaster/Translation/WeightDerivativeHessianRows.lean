import Certificate.WeightDerivativeHessianRows
import Translation.WeightDerivativeEvaluation
import Translation.JetSelectedIndex
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown NumericalCertificates RealNode
open scoped Matrix
open private hessianEntry axialArgs axialResidual frobeniusNormRows hessianNormChoice
  from Certificate.WeightDerivativeHessianRows
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

private theorem hessianEntry_eval {Γ : List TensorTy} (s : Slot Γ (Mat 3 3))
    (env : Tuple Tensor Γ) (i j : Fin 3) :
    (hessianEntry s i j).eval env = fun _ => env.get s (pairCoord i j) := by
  funext o
  exact sum_delta_matrix (env.get s) i j

private def matrixTensor (M : Matrix (Fin 3) (Fin 3) ℝ) : Tensor (Mat 3 3) :=
  fun o => M (o 0) (o 1)

private def axialError (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (M 0 1)^2 + (M 1 0)^2 + (M 1 2)^2 + (M 2 1)^2 + (M 2 0-M 0 2)^2

private theorem axialError_eq_zero (M : Matrix (Fin 3) (Fin 3) ℝ) :
    axialError M = 0 ↔ AxialEntries M := by
  constructor
  · intro h
    unfold axialError at h
    have h₁ := sq_nonneg (M 0 1)
    have h₂ := sq_nonneg (M 1 0)
    have h₃ := sq_nonneg (M 1 2)
    have h₄ := sq_nonneg (M 2 1)
    have h₅ := sq_nonneg (M 2 0-M 0 2)
    have hxy : M 0 1 = 0 := by nlinarith only [h,h₂,h₃,h₄,h₅]
    have hyx : M 1 0 = 0 := by nlinarith only [h,h₁,h₃,h₄,h₅]
    have hyz : M 1 2 = 0 := by nlinarith only [h,h₁,h₂,h₄,h₅]
    have hzy : M 2 1 = 0 := by nlinarith only [h,h₁,h₂,h₃,h₅]
    have hzx : M 2 0 = M 0 2 := by nlinarith only [h,h₁,h₂,h₃,h₄]
    intro i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact hxy | exact hyx | exact hyz | exact hzy | exact hzx
  · intro h
    have hxy : M 0 1 = 0 := h 0 1
    have hyx : M 1 0 = 0 := h 1 0
    have hyz : M 1 2 = 0 := h 1 2
    have hzy : M 2 1 = 0 := h 2 1
    have hzx : M 2 0 = M 0 2 := h 2 0
    simp [axialError, hxy, hyx, hyz, hzy, hzx]

private theorem axialArgs_eval (M : Matrix (Fin 3) (Fin 3) ℝ) :
    axialArgs.eval (.cons (matrixTensor M) .nil) =
      .cons (fun _ => M 0 0) (.cons (fun _ => M 0 2)
        (.cons (fun _ => M 1 1) (.cons (fun _ => M 2 2) .nil))) := by
  simp only [axialArgs, withInputs, inputRefs, liftRefs, withBound,
    TensorMap.eval, selectTensors, Tuple.get, hessianEntry_eval]
  rfl

private theorem axialResidual_eval (M : Matrix (Fin 3) (Fin 3) ℝ) :
    axialResidual.eval (.cons (matrixTensor M) .nil) =
      .cons (fun _ => axialError M) .nil := by
  simp only [axialResidual, withInputs, inputRefs, liftRefs, withBound,
    TensorMap.eval, selectTensors, Tuple.get, hessianEntry_eval]
  change Tuple.cons (F := Tensor) (a := R0)
    (fun _ => ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      ∑ _ : Coord [], ∑ _ : Coord [], axialError M) .nil = _
  simp [Coord]

private theorem frobeniusNormRows_eval (M : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusNormRows.eval (.cons (matrixTensor M) .nil) =
      .cons (fun _ => Real.sqrt (∑ i, ∑ j, (M i j)^2)) .nil := by
  change Tuple.cons (F := Tensor) (a := R0)
    (fun _ => ∑ _ : Coord [], Real.sqrt (∑ u : Coord [3,3], (M (u 0) (u 1))^2)) .nil = _
  have entry (i j : Fin 3) : M ((pairCoord i j) 0) ((pairCoord i j) 1) = M i j := rfl
  rw [sumMatrix]
  simp [Coord, entry]

private theorem hessianNormChoice_eval (err axial frob : ℝ) :
    hessianNormChoice.eval (.cons (fun _ => err) (.cons (fun _ => axial)
      (.cons (fun _ => frob) .nil))) =
      .cons (fun _ => if 0 ≤ -err then axial else frob) .nil := by
  have sub_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (x y : Expr V .real) :
      (x - y).eval env = (x.eval env : ℝ) - y.eval env := rfl
  simp only [hessianNormChoice, withInputs, inputRefs, liftRefs, withBound, withVars, scalarSlot,
    TensorMap.eval, selectTensors, Tuple.get, Step.eval, sumPositions, lookup,
    JetSpline.nonnegativeSide_eval, sub_eval, Expr.eval]
  by_cases h : 0 ≤ -err <;> simp [Coord,h]

open Classical in
theorem hessianUpperRows_eval (M : Matrix (Fin 3) (Fin 3) ℝ) :
    hessianUpperRows.eval (.cons (fun u => M (u 0) (u 1)) .nil) =
      .cons (fun _ => if AxialEntries M then axialHessianNorm (M 0 0) (M 0 2) (M 1 1) (M 2 2)
        else Real.sqrt (∑ i, ∑ j, (M i j)^2)) .nil := by
  change hessianUpperRows.eval (.cons (matrixTensor M) .nil) = _
  simp only [hessianUpperRows, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, axialArgs_eval,
    axialResidual_eval, frobeniusNormRows_eval, axialHessianNormRows_eval, Tuple.append,
    hessianNormChoice_eval]
  have hl : 0 ≤ axialError M := by unfold axialError; positivity
  have h : 0 ≤ -axialError M ↔ AxialEntries M :=
    ⟨fun hn => (axialError_eq_zero M).mp (le_antisymm (neg_nonneg.mp hn) hl),
      fun ha => by rw [(axialError_eq_zero M).mpr ha, neg_zero]⟩
  simp only [h]

theorem hessianUpperRows_jet_eval (J : ScalarJet) (y : Space) :
    hessianUpperRows.eval (.cons (fun u => jetHessian J y (u 0) (u 1)) .nil) =
      .cons (fun _ => jetHessianUpper J y) .nil := by
  rw [hessianUpperRows_eval, jetHessianUpper]
  by_cases h : AxialEntries (jetHessian J y)
  · rw [ite_eq_left h, ite_eq_left h]
    simp [jetAxialNorm, axialHessianNormRows_eval, Tuple.get]
  · rw [ite_eq_right h, ite_eq_right h]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
