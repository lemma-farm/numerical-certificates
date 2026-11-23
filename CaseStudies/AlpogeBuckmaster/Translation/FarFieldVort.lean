import Auxiliary.FarFieldVort
import Auxiliary.Displacement
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.FarFieldVort

open NumericalCertificates DefectFields ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (radialUnit angularUnit axialUnit)
open Breakdown.CertCell.CellCalculus (opBound)
open private vortStep waveMargin from Certificate.FarFieldVort
open private tensorAlt frameEntry vortStep_eval frame_eval applyMat_eval projectFrame_eval
  applyMean_eval waveMargin_eval from Auxiliary.FarFieldVort
open private sum_coord clm_coord inner_coord from Translation.DefectFieldsCoordinates
open private gate_eq scalarCoord from Auxiliary.DefectFields
open private withInputs withBound from NumericalCertificates.DSL

noncomputable section

def hessianTensor (h : HessianEntries) : Tensor H3 :=
  fun x => h (x 0) (x 1) (x 2)

private theorem vortGradMap_coord (H : Space →L[ℝ] Space →L[ℝ] Space) (u : Space) (i : Fin 3) :
    CoerciveWeak.vortGradMap H u i = ∑ j, vortGrad H i j * u j := by
  simp [CoerciveWeak.vortGradMap, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, sum_coord, PiLp.smul_apply, smul_eq_mul, unitVector,
    EuclideanSpace.inner_single_left, PiLp.single_apply, mul_ite, mul_comm]

/-- The contraction uses the differentiation direction as the first input of
the bilinear Hessian and the curl direction as its second input. -/
theorem vortGradient_eval (H : Space →L[ℝ] Space →L[ℝ] Space) (i j : Fin 3) :
    (vortGradient.eval (.cons (hessianTensor (hessian H)) .nil)).get .here (pairCoord i j) =
      CoerciveWeak.vortGradMap H (unitVector j) i := by
  change (vortStep .here).eval (.cons (hessianTensor (hessian H)) .nil) (pairCoord i j) = _
  rw [vortStep_eval, vortGradMap_coord]
  simp [tensorAlt, Tuple.get, hessianTensor, hessian, vortGrad, alternatingSymbol, unitVector,
    PiLp.single_apply, mul_ite]
  rfl

private theorem frameEntry_eq (θ : ℝ) (i a : Fin 3) : frameEntry θ i a = frameUnit θ a i := by
  fin_cases i <;> fin_cases a <;>
    simp [frameEntry, gate_eq, frameUnit, radialUnit, angularUnit, axialUnit, PiLp.add_apply]

private theorem frameMap_coord (θ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (u : Space) (i : Fin 3) :
    CellMatField.frameMap θ M u i =
      ∑ a, frameUnit θ a i * (∑ b, M a b * ∑ j, frameUnit θ b j * u j) := by
  simp only [CellMatField.frameMap, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_coord, PiLp.smul_apply,
    smul_eq_mul, inner_coord, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  ring

def waveArguments (H : Space →L[ℝ] Space →L[ℝ] Space) (M : Fin 3 → Fin 3 → ℂ)
    (θ : ℝ) (u : Space) (b ε : ℝ) : Tuple Tensor [H3, CMat 3 3, R0, V3, R0, R0] :=
  .cons (hessianTensor (hessian H)) (.cons (fun x => M (x 0) (x 1)) (.cons (fun _ => θ)
    (.cons (fun x => u (x 0)) (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))))

private theorem vecCoord_complete (x : Coord [3]) : vecCoord (x 0) = x := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

attribute [local irreducible] Step.eval in
theorem wave_eval (H : Space →L[ℝ] Space →L[ℝ] Space) (M : Fin 3 → Fin 3 → ℂ)
    (θ : ℝ) (u : Space) (b ε : ℝ) (o : Coord []) :
    (wave.eval (waveArguments H M θ u b ε)).get .here o =
      b * ‖u‖ - ‖CoerciveWeak.vortGradMap H u - CellMatField.frameMap θ (fun a j => (M a j).re) u‖ + ε := by
  conv_lhs =>
    arg 1
    arg 1
    unfold wave withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, waveMargin_eval]
  rw [ShiftEnclosure.normSq_eval _ _ u (fun _ => rfl)]
  rw [ShiftEnclosure.distance_eval _ _ _
      (CellMatField.frameMap θ (fun a j => (M a j).re) u) (CoerciveWeak.vortGradMap H u)]
  · rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rfl
  · intro x
    nth_rw 1 [← vecCoord_complete x]
    simp only [Tuple.get, waveArguments, applyMat_eval, frameMap_coord, frame_eval, applyMean_eval,
      projectFrame_eval, frameEntry_eq]
    rfl
  · intro x
    nth_rw 1 [← vecCoord_complete x]
    simp only [Tuple.get, waveArguments, applyMat_eval, vortGradMap_coord, vortStep_eval,
      hessianTensor, hessian, tensorAlt, alternatingSymbol, vortGrad]
    rfl

private theorem scalarPositive (v : Tuple Tensor [R0]) :
    allPositive [[]] v ↔ 0 < v.get .here scalarCoord := by
  cases v with
  | cons v tail =>
    cases tail
    change ((∀ x, 0 < v x) ∧ True) ↔ 0 < v scalarCoord
    exact ⟨fun h => h.1 scalarCoord, fun h => ⟨fun x => by
      rwa [show x = scalarCoord from funext (fun i => Fin.elim0 i)], trivial⟩⟩

/-- Positivity at every positive slack gives the paper's complex operator bound. -/
theorem mean_iff_opBound (M : Fin 3 → Fin 3 → ℂ) (b : ℝ) :
    (∀ u ε, 0 < ε → allPositive [[]] (mean.eval (meanArguments M u b ε))) ↔ opBound M b := by
  simp only [scalarPositive, mean_eval, opBound]
  constructor
  · intro h u
    exact sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 (h u))
  · intro h u ε hε
    exact (nonnegative_iff_positive_slack _).1 (sub_nonneg.mpr (h u)) ε hε

theorem wave_iff_bound (H : Space →L[ℝ] Space →L[ℝ] Space) (M : Fin 3 → Fin 3 → ℂ)
    (θ : ℝ) (u : Space) (b : ℝ) :
    (∀ ε, 0 < ε → allPositive [[]] (wave.eval (waveArguments H M θ u b ε))) ↔
      ‖CoerciveWeak.vortGradMap H u - CellMatField.frameMap θ (fun a j => (M a j).re) u‖ ≤ b * ‖u‖ := by
  simp only [scalarPositive, wave_eval, ← nonnegative_iff_positive_slack, sub_nonneg]

end
end AlpogeBuckmaster.Translation.FarFieldVort
