import Translation.FourierReferenceSecantMap
import Translation.FourierReferenceAmplitude
import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode WeightEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak Filter
open InstantiationCandidate (Layout)
open private coefficientTuple from Translation.FourierReferenceAmplitude
open private fieldWitness given_eq from Translation.FourierReferenceCandidate
open private complexLift from Certificate.FourierReferenceSecant
open private referenceInput_eval from Translation.ReferenceInstantiationData
open private cnormSq_flattenGrad norm_complexSpace from Translation.WeightEnclosureAdmissible
open TensorMap (pipeMaps_eval pairMaps_eval)
open scoped Topology
noncomputable section

set_option maxHeartbeats 1000000

/-- Every positive step below a chosen radius and every positive rounding
slack must pass. The data and the finite curvature allowance are fixed. -/
def SecantChecks (m : TensorMap [P,R0,Vec 3,R0] [CVec n]) (data : Tensor P)
    (σ : ℝ) (y : Space) (radius bound curvature : ℝ) : Prop :=
  ∀ h ∈ Set.Ioo 0 radius, ∀ ε > 0,
    0 < h*(bound+h*curvature) - Real.sqrt (cnormSq (fun j =>
      (m.eval (incrementInputs data σ y h)).get .here (vecCoord j))) + ε

private theorem inv_scale_amplitude {I : Type*} [Fintype I] (u : I → ℂ) {h : ℝ} (hh : 0 < h) :
    Real.sqrt (cnormSq (h⁻¹ • u)) = h⁻¹ * Real.sqrt (cnormSq u) := by
  unfold cnormSq
  simp only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le), mul_pow]
  rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.mpr hh.le)]

private theorem amp_le_of_increment {I : Type*} [Fintype I] (u : I → ℂ) {h b curvature : ℝ}
    (hh : 0 < h) (pass : ∀ ε > 0, 0 < h*(b+h*curvature)-Real.sqrt (cnormSq u)+ε) :
    Real.sqrt (cnormSq (h⁻¹ • u)) ≤ b+h*curvature := by
  have hpass := sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 pass)
  rw [inv_scale_amplitude u hh]
  calc
    _ ≤ h⁻¹ * (h*(b+h*curvature)) := mul_le_mul_of_nonneg_left hpass (inv_nonneg.mpr hh.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

private theorem curl_smul (a : ℝ) (u : Fin 3 × Fin 3 → ℂ) :
    curlOfGrad (a • u) = a • curlOfGrad u := by
  funext i
  simp only [curlOfGrad, Pi.smul_apply, Complex.real_smul, Finset.mul_sum, mul_left_comm]

private theorem gradient_le (m : TensorMap [P,R0,Vec 3,R0] [CVec 9]) (data : Tensor P)
    (f : Space → Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (σ : ℝ) (y : Space) (radius bound curvature : ℝ)
    (hr : 0 < radius)
    (eval : ∀ h, m.eval (incrementInputs data σ y h) = .cons (fun u => flattenGrad (increment f y h) (u 0)) .nil)
    (limit : ∀ ij, Tendsto (fun h => coordinateSecant f y h ij) (𝓝[>] (0 : ℝ)) (𝓝 (g ij)))
    (checks : SecantChecks m data σ y radius bound curvature) : Real.sqrt (cnormSq g) ≤ bound := by
  rw [← cnormSq_flattenGrad]
  apply le_of_secantBounds hr (amplitude_tendsto (fun j => limit ((finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm j)))
  intro h hh
  apply amp_le_of_increment (flattenGrad (increment f y h)) hh.1
  intro ε he
  have val : (fun j : Fin 9 => (m.eval (incrementInputs data σ y h)).get .here (vecCoord j)) =
      flattenGrad (increment f y h) := by
    funext j
    erw [eval h]
    rfl
  have pass := checks h hh ε he
  erw [val] at pass
  exact pass

private theorem curl_le (m : TensorMap [P,R0,Vec 3,R0] [CVec 3]) (data : Tensor P)
    (f : Space → Fin 3 → ℂ) (g : Fin 3 × Fin 3 → ℂ) (σ : ℝ) (y : Space) (radius bound curvature : ℝ)
    (hr : 0 < radius)
    (eval : ∀ h, m.eval (incrementInputs data σ y h) = .cons (fun u => curlOfGrad (increment f y h) (u 0)) .nil)
    (limit : ∀ ij, Tendsto (fun h => coordinateSecant f y h ij) (𝓝[>] (0 : ℝ)) (𝓝 (g ij)))
    (checks : SecantChecks m data σ y radius bound curvature) : Real.sqrt (cnormSq (curlOfGrad g)) ≤ bound := by
  apply le_of_secantBounds hr (amplitude_tendsto (curl_tendsto limit))
  intro h hh
  change Real.sqrt (cnormSq (curlOfGrad (h⁻¹ • increment f y h))) ≤ _
  rw [curl_smul]
  apply amp_le_of_increment (curlOfGrad (increment f y h)) hh.1
  intro ε he
  have val : (fun j : Fin 3 => (m.eval (incrementInputs data σ y h)).get .here (vecCoord j)) =
      curlOfGrad (increment f y h) := by
    funext j
    erw [eval h]
    rfl
  have pass := checks h hh ε he
  erw [val] at pass
  exact pass

private theorem modeSamples (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset Harmonic)
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (ξ : Harmonic) (σ : ℝ)
    (eval : ∀ y i, ((referenceVelocityMap s ξ).eval (velocityInputs w.val σ y)).get .here (vecCoord i) =
      modeVel ξ (ReferenceInstantiation.decodedData s w.val reps D count).given σ y i) :
    ∀ y, (referenceVelocityMap s ξ).eval (velocityInputs w.val σ y) =
      .cons (fun u => modeVel ξ (ReferenceInstantiation.decodedData s w.val reps D count).given σ y (u 0)) .nil :=
  fun y => coefficientTuple _ _ (eval y)

/-- The two modal first-derivative bounds hold on the full Cartesian space.
The derivative obtained from a secant is the paper's corotated coefficient. -/
theorem referenceModalSecantBounds
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset Harmonic)
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (modes : ReferenceModes (ReferenceInstantiation.decodedData s w.val reps D count) (ReferenceInstantiation.shape s w.val))
    (regular : DifferentiableKeys (ReferenceInstantiation.shape s w.val).params (ReferenceInstantiation.shape s w.val).model)
    (ξ : Harmonic) (σ : ℝ) (y : Space) (radius bGrad bVort gradCurvature vortCurvature : ℝ) (hr : 0 < radius)
    (eval : ∀ z i, ((referenceVelocityMap s ξ).eval (velocityInputs w.val σ z)).get .here (vecCoord i) =
      modeVel ξ (ReferenceInstantiation.decodedData s w.val reps D count).given σ z i)
    (gradient : SecantChecks (gradientIncrementMap (referenceVelocityMap s ξ)) w.val σ y radius bGrad gradCurvature)
    (vorticity : SecantChecks (curlIncrementMap (referenceVelocityMap s ξ)) w.val σ y radius bVort vortCurvature) :
    let W := (ReferenceInstantiation.decodedData s w.val reps D count).given
    Coercive.gradAmp (gradField W) ξ σ y ≤ bGrad ∧ Coercive.vortAmp (gradField W) ξ σ y ≤ bVort := by
  intro W
  let f := modeVel ξ W σ
  have sample := modeSamples s w reps D count ξ σ eval
  have limit := tendsto_modeSecant _ _ modes regular ξ σ y
  exact ⟨gradient_le _ _ f _ σ y radius bGrad gradCurvature hr
      (fun h => gradientIncrementMap_eval _ _ σ y h f sample) limit gradient,
    curl_le _ _ f _ σ y radius bVort vortCurvature hr
      (fun h => curlIncrementMap_eval _ _ σ y h f sample) limit vorticity⟩

/-- Real curl is controlled by the same undivided stencil applied to the
physical field, so the check bounds the full curl before taking its norm. -/
theorem physicalCurlSecantBound (v : TensorMap [P,R0,Vec 3] [CVec 3]) (data : Tensor P)
    (f : Space → Space) (σ : ℝ) (y : Space) (radius bound curvature : ℝ) (hr : 0 < radius)
    (regular : DifferentiableAt ℝ f y)
    (sample : ∀ z, v.eval (velocityInputs data σ z) = .cons (fun u => (f z (u 0) : ℂ)) .nil)
    (checks : SecantChecks (curlIncrementMap v) data σ y radius bound curvature) :
    ‖curlVec (fderiv ℝ f y)‖ ≤ bound := by
  rw [← norm_complexSpace]
  have h : curlOfGrad (complexGradient (fderiv ℝ f y)) = complexSpace (curlVec (fderiv ℝ f y)) := by
    funext i
    exact curlOfGrad_complexGradient _ i
  rw [← h]
  exact curl_le _ _ (fun z i => (f z i : ℂ)) _ σ y radius bound curvature hr
    (fun t => curlIncrementMap_eval _ _ σ y t _ sample) (tendsto_realSecant f y regular) checks

private theorem complexLift_eval (u : Tuple Tensor [Vec 3]) (i : Fin 3) :
    (complexLift.eval u).get .here (vecCoord i) = (u.get .here (vecCoord i) : ℂ) := by
  cases u with
  | cons a rest =>
    cases rest
    change (∑ t : Coord [3], (a t : ℂ) * (CoordinateEvaluation.gate i (t 0) : ℂ)) = _
    exact CoordinateEvaluation.sum_gate_vec _ _

attribute [local irreducible] ProfileField.evaluate ReferenceInstantiation.referenceInput

/-- The real stencil reads the identical reference field installed in the cell data. -/
theorem referenceFieldMap_eval
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset Harmonic)
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (σ : ℝ) (y : Space) (i : Fin 3) :
    ((referenceFieldMap s).eval (velocityInputs w.val σ y)).get .here (vecCoord i) =
      ((ReferenceInstantiation.decodedData s w.val reps D count).given σ y i : ℂ) := by
  let c := ReferenceInstantiation.chart s
  let rs := ReferenceInstantiation.members s
  let ref := fieldWitness s w
  rw [referenceFieldMap, pipeMaps_eval, complexLift_eval, pipeMaps_eval, pairMaps_eval, pipeMaps_eval]
  change (((ProfileField.evaluate c rs).eval (((ReferenceInstantiation.referenceInput s).eval (.cons w.val .nil)).append
    (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
      (vecCoord i) : ℂ) = _
  rw [referenceInput_eval, given_eq s w reps D count (agree _ _ ref)]
  have val := agree c rs ref (fun _ => 0) σ y i
  change _ = shapeInfoField (ProfileField.movedShapeParams c rs ref.val (fun _ => 0))
    (ProfileField.givenJets c rs ref.val).model σ y i at val
  have base : ProfileField.movedShapeParams c rs ref.val (fun _ => 0) = ProfileField.shapeParams c rs ref.val := by
    simp [ProfileField.movedShapeParams, Breakdown.CellReduction.Instantiation.movedParams,
      Breakdown.CellReduction.Instantiation.phaseRate]
  rw [base] at val
  exact congrArg Complex.ofReal val

/-- The physical reference curl estimate applies at every point of the same
decoded cell data, including rotated samples at axes and chart knots. -/
theorem referencePhysicalCurlSecantBound
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset Harmonic)
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (regular : DifferentiableKeys (ReferenceInstantiation.shape s w.val).params (ReferenceInstantiation.shape s w.val).model)
    (σ : ℝ) (y : Space) (radius bound curvature : ℝ) (hr : 0 < radius)
    (checks : SecantChecks (curlIncrementMap (referenceFieldMap s)) w.val σ y radius bound curvature) :
    ‖curlVec (fderiv ℝ ((ReferenceInstantiation.decodedData s w.val reps D count).given σ) y)‖ ≤ bound := by
  let f := ReferenceInstantiation.shape s w.val
  let d := ReferenceInstantiation.decodedData s w.val reps D count
  have diff : DifferentiableAt ℝ (d.given σ) y := by
    rw [given_eq s w reps D count (agree _ _ (fieldWitness s w))]
    change DifferentiableAt ℝ (realPartVec ∘ fun z =>
      ∑ κ ∈ f.model.keys, keyVector f.params κ (f.model.amp κ) σ z) y
    apply realPartVec.differentiableAt.comp
    exact (HasFDerivAt.fun_sum fun κ hk => (regular κ hk σ y).hasFDerivAt).differentiableAt
  exact physicalCurlSecantBound _ _ (d.given σ) σ y radius bound curvature hr diff
    (fun z => coefficientTuple _ _ (referenceFieldMap_eval agree s w reps D count σ z)) checks

end
end AlpogeBuckmaster.Translation.FourierReference
