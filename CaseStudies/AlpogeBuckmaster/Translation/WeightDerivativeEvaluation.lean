import Translation.WeightDerivativeTables
import Translation.WeightDerivativeNorms

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields
open NumericalCertificates RealNode ComplexNode Matrix
open scoped ContDiff Topology
noncomputable section

private abbrev scalarCoord : Coord [] := fun i => Fin.elim0 i

def jetGradient (J : ScalarJet) (y : Space) : Fin 3 → ℝ :=
  fun i => J.first y (unitVector i)

def jetHessian (J : ScalarJet) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => J.second y (unitVector j) (unitVector i)

/-- Evaluate the gradient magnitude from the three computed Cartesian entries. -/
def jetGradientNorm (J : ScalarJet) (y : Space) : ℝ :=
  (gradientNormRows.eval (.cons (fun u => jetGradient J y (u 0)) .nil)).get .here scalarCoord

theorem jetGradientNorm_eq {J : ScalarJet} {U : Set Space} (sound : J.Sound U)
    {y : Space} (hy : y ∈ U) : jetGradientNorm J y = ‖fderiv ℝ J.value y‖ := by
  rw [jetGradientNorm,gradientNormRows_eval,norm_clm_eq_cartesian]
  change Real.sqrt (∑ i, (jetGradient J y i)^2) = _
  simp only [jetGradient,sound.fderiv hy]

def jetAxialNorm (J : ScalarJet) (y : Space) : ℝ :=
  let M := jetHessian J y
  (axialHessianNormRows.eval (.cons (fun _ => M 0 0) (.cons (fun _ => M 0 2)
    (.cons (fun _ => M 1 1) (.cons (fun _ => M 2 2) .nil))))).get .here scalarCoord

def AxialEntries (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ i j, M i j = (!![M 0 0,0,M 0 2; 0,M 1 1,0; M 0 2,0,M 2 2] : Matrix (Fin 3) (Fin 3) ℝ) i j

theorem jetAxialNorm_eq {J : ScalarJet} {U : Set Space} (sound : J.Sound U)
    (openU : IsOpen U) {y : Space} (hy : y ∈ U) (block : AxialEntries (jetHessian J y)) :
    jetAxialNorm J y = ‖iteratedFDeriv ℝ 2 J.value y‖ := by
  let M := jetHessian J y
  change (axialHessianNormRows.eval (.cons (fun _ => M 0 0) (.cons (fun _ => M 0 2)
    (.cons (fun _ => M 1 1) (.cons (fun _ => M 2 2) .nil))))).get .here scalarCoord = _
  rw [axialHessianNormRows_eval]
  change axialHessianNorm (M 0 0) (M 0 2) (M 1 1) (M 2 2) = _
  symm
  apply norm_cml_eq_axial
  intro i j
  rw [sound.iteratedFDeriv openU hy]
  exact block i j

open Classical in
/-- Use the spectral formula if the entries have the axial block form,
and the Frobenius quantity for an arbitrary evaluated Hessian. -/
def jetHessianUpper (J : ScalarJet) (y : Space) : ℝ :=
  if AxialEntries (jetHessian J y) then jetAxialNorm J y
  else Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (jetHessian J y i j)^2)

theorem jetHessianUpper_sound {J : ScalarJet} {U : Set Space} (sound : J.Sound U)
    (openU : IsOpen U) {y : Space} (hy : y ∈ U) :
    ‖iteratedFDeriv ℝ 2 J.value y‖ ≤ jetHessianUpper J y := by
  unfold jetHessianUpper
  split
  · rename_i block
    exact (jetAxialNorm_eq sound openU hy block).ge
  · simpa only [jetHessian, sound.iteratedFDeriv openU hy] using
      norm_cml_le_frobenius (iteratedFDeriv ℝ 2 J.value y)

/-- Away from the cell cuts, the selected packed gradient is exact and the
selected Hessian representation encloses the paper operator norm. -/
theorem packedSelectedNorms_sound (P : ChartParams) (s : ScalarBlock width)
    (w : Tensor (CVec width)) (decay : ℕ) (y : Space) (hL : 0 < P.L0) (hy : y ≠ 0)
    (away : AwayFromWeightCuts P (decodeScalar s decay w) y) :
    let J := packedSelectedCell P s w decay y
    let f := (decodeScalar s decay w).eval P
    jetGradientNorm J y = ‖fderiv ℝ f y‖ ∧ ‖iteratedFDeriv ℝ 2 f y‖ ≤ jetHessianUpper J y := by
  intro J f
  have germ : f =ᶠ[𝓝 y] J.value := by
    rw [packedSelectedCell_value]
    exact scalar_eval_locally P (decodeScalar s decay w) y hL hy away
  have hs : J.Sound nonOrigin := packedSelectedCell_sound P s w decay y hL
  constructor
  · rw [germ.fderiv_eq]
    exact jetGradientNorm_eq hs hy
  · rw [(germ.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]
    exact jetHessianUpper_sound hs nonOrigin_open hy

end
end AlpogeBuckmaster.Translation.WeightEnclosure
