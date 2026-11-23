import UpstreamFieldCheck
import Translation.FourierReferenceCandidate
import Breakdown.CertCell.ShapeFieldModes
import Breakdown.CertCell.ShapeFieldExpandGrad
import Breakdown.CertCell.ShapeFieldExpansion
import Breakdown.CertCell.ShapeTypeOneOff
import Breakdown.CertCell.ShapeTypeOneOrigin
import Breakdown.CertCell.ShapeTypeOneSmooth
import Breakdown.CertCell.ShapeTypeTwoOff
import Breakdown.CertCell.ShapeTypeTwoOrigin
import Breakdown.CertCell.ShapeTypeTwoSmooth
import Breakdown.CertCell.ShapeOriginProfile
import Breakdown.CertCell.ShapeAngularFactor

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak
open Breakdown.CertCell.GivenShape.Internal.GradExpand
open InstantiationCandidate (Layout)

private theorem slopeBound : JoinedSplineGradSlopeBound :=
  joinedSplineGradSlopeBound_of_smooth joinedSplineSmooth

private theorem typeOneSmooth : TypeOneKeySmooth :=
  typeOneKeySmooth_of_off_origin (typeOneKey_off_of angularFactor_contDiffOn)
    (fun P D κ σ hP hD hκ h => typeOneKey_origin joinedSplineSmooth slopeBound
      splineDerivatives_holds P D κ σ hP hD hκ h)

private theorem typeTwoSmooth : TypeTwoKeySmooth :=
  typeTwoKeySmooth_of
    (fun P D κ σ hP hD hκ h => typeTwoKey_offOrigin_of joinedSplineSmooth splineDerivatives_holds
      slopeBound originProfileSmooth P D κ σ hP hD hκ h)
    (fun P D κ σ hP hD hκ h => typeTwoKey_near_origin_of joinedSplineSmooth slopeBound P D κ σ hP hD hκ h)

private theorem projectsWaves : ProjectsWaves :=
  fun _ _ s ν w f b hf ξ => Breakdown.modeAverage_of_waveSum s ν w f b hf ξ

private theorem differentiableKeys_of_valid (P : ShapeParams) (D : TimeFieldData)
    (hP : IsShapeParams P) (hD : IsTimeFieldData D) :
    ∀ κ ∈ D.keys, ∀ σ, Differentiable ℝ (keyVector P κ (D.amp κ) σ) := by
  intro κ hκ σ
  by_cases h : κ.label.1 = 0
  · exact (typeTwoSmooth P D κ σ hP hD hκ h).smooth.differentiable (by simp)
  · exact (typeOneSmooth P D κ σ hP hD hκ h).smooth.differentiable (by simp)

/-- The gradient-wave identity used in the upstream proof of `gradientSpan_of_keyDiff`. -/
private theorem gradientWaves (P : ShapeParams) (D : TimeFieldData) (hP : IsShapeParams P)
    (hD : IsTimeFieldData D) : GradientWaves P D := by
  have hdiff := differentiableKeys_of_valid P D hP hD
  intro σ y τ φ ij
  simp only [gradField]
  rw [fderiv_shapeField P D (σ + τ) (fun κ hκ => hdiff κ hκ (σ + τ))]
  have hsum : (∑ κ ∈ D.keys, fderiv ℝ (keyVector P κ (D.amp κ) (σ + τ)) (axialRot φ y)
      (axialRot φ (unitVector ij.2))) = ∑ κ ∈ D.keys, twistVec (harmonicAngle P.azimuthOrder κ τ φ) φ
        (fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector ij.2)) :=
    Finset.sum_congr rfl fun κ hκ => key_fderiv_shift_rot P D hD hκ σ τ φ y _
      (hdiff κ hκ (σ + τ)) (hdiff κ hκ σ)
  rw [hsum, unrot_realPart_sum]
  rfl

theorem exactModes_checked (P : ShapeParams) (D : TimeFieldData) (hP : IsShapeParams P)
    (hD : IsTimeFieldData D) : ExactModes P D :=
  exactModes projectsWaves P D hD (fieldModeFormula P D hP hD) (gradientWaves P D hP hD)
    (Internal.SecondDerivExpand.secondDeriv_integrand P D hD)
    (fun κ hκ σ y => keyConjugate P D κ σ y hD hκ)

theorem witness_exactModes (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) :
    ExactModes (ProfileField.shapeParams c rs w.val) (ProfileField.givenJets c rs w.val).model :=
  exactModes_checked _ _ (ProfileField.shapeParams_valid c rs w)
    (ProfileField.givenJets_model_valid _ (ProfileField.isGivenJetData_of_witness c rs w))

theorem witness_differentiableKeys (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) :
    let P := ProfileField.shapeParams c rs w.val
    let D := (ProfileField.givenJets c rs w.val).model
    ∀ κ ∈ D.keys, ∀ σ, Differentiable ℝ (keyVector P κ (D.amp κ) σ) :=
  differentiableKeys_of_valid _ _ (ProfileField.shapeParams_valid c rs w)
    (ProfileField.givenJets_model_valid _ (ProfileField.isGivenJetData_of_witness c rs w))

theorem referenceModes_checked
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    ReferenceModes (ReferenceInstantiation.decodedData s w.val reps D count)
      (ReferenceInstantiation.shape s w.val) :=
  referenceModes_of_witness witness_exactModes ProfileField.agreesWithPaper_of_witness s w reps D count

theorem reference_harmonics_span_checked
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (q : Fin s.base.base.rowShift.shift.chart.parameters → ℝ) (σ : ℝ) (y : Space) (i : Fin 3) :
    let d := ReferenceInstantiation.decodedData s w.val reps D count
    d.given σ y i = ∑ ξ ∈ (d.bounds q).harmonics, (modeVel ξ d.given σ y i).re :=
  reference_harmonics_span ProfileField.agreesWithPaper_of_witness
    (fun c rs v => (witness_exactModes c rs v).velocity) s w reps D count q σ y i

private theorem witness_velocitySymmetries (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) :
    let P := ProfileField.shapeParams c rs w.val
    let D := (ProfileField.givenJets c rs w.val).model
    VelocityFormula P D ∧ ConjugateKeys P D ∧ FlipKeys P D := by
  intro P D
  have hD : IsTimeFieldData D :=
    ProfileField.givenJets_model_valid _ (ProfileField.isGivenJetData_of_witness c rs w)
  refine ⟨(witness_exactModes c rs w).velocity, fun k hk σ y => keyConjugate P D k σ y hD hk, ?_⟩
  intro k hk σ y i
  have hf := congrFun (keyFlip_holds P D k σ (flipPoint y) hD hk) i
  rw [ProfileField.flipPoint_involutive y] at hf
  fin_cases i <;> simpa [flipVec, frameSign] using hf

theorem referenceVelocityMap_checked
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (ξ : Harmonic) (σ : ℝ) (y : Space) (i : Fin 3) :
    let d := ReferenceInstantiation.decodedData s w.val reps D count
    ((referenceVelocityMap s ξ).eval
      (.cons w.val (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))).get .here
      (vecCoord i) = modeVel ξ d.given σ y i :=
  referenceVelocityMap_modeVel ProfileField.agreesWithPaper_of_witness witness_velocitySymmetries s w reps D count
    ξ σ y i

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.exactModes_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exactModes_checked

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.witness_exactModes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_exactModes

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.referenceModes_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms referenceModes_checked

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.reference_harmonics_span_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reference_harmonics_span_checked

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.referenceVelocityMap_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms referenceVelocityMap_checked

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.witness_differentiableKeys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_differentiableKeys

end AlpogeBuckmaster.Translation.FourierReference
