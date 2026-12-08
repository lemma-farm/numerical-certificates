import Certificate.InstanceDataReductionSecants
import Translation.InstanceDataReduction
import Translation.FourierReferenceSecant

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction

open NumericalCertificates RealNode ComplexNode FourierReference
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem Breakdown.CoerciveWeak
open private replay_eval from Translation.InstanceDataReduction
open private fieldWitness from Translation.FourierReferenceCandidate
open TensorMap (pipeMaps_eval)
noncomputable section

set_option maxHeartbeats 1200000

private theorem referenceInput_eval (s : Layout n width c nE nM) (w : Tensor (Data s)) :
    (secantReferenceInput s).eval (.cons w .nil) =
      .cons (ReductionView.referenceData s.base s.model w) .nil := by
  simp only [secantReferenceInput, potentialInput, pipeMaps_eval]
  rfl

theorem secantReferenceArgs_eval (s : Layout n width c nE nM) (w : Tensor (Data s))
    (σ : ℝ) (y : Space) (h : ℝ) :
    (secantReferenceArgs s).eval (incrementInputs w σ y h) =
      incrementInputs (ReductionView.referenceData s.base s.model w) σ y h := by
  unfold secantReferenceArgs
  erw [replay_eval, referenceInput_eval]
  rfl

def secantReferenceWitness (s : Layout n width c nE nM) (w : (certificate s).witness) :
    (ReferenceInstantiation.certificate s.base.base.base).witness :=
  let b := ReductionAdjoint.baseWitness s.base (rootWitness s w)
  let t := FrozenEnclosureCandidate.potentialWitness s.base.base b
  let r := LinkedPotentials.baseWitness s.base.base t
  AppendBlock.baseWitness (ReferenceInstantiation.certificate s.base.base.base)
    (AdjointLinks.coefficientBlock (parameters s)) r

private theorem from_cumulative_check (s : Layout n width c nE nM) (w : Tensor (Data s))
    (m : TensorMap [ReferenceInstantiation.Data s.base.base.base,R0,Vec 3,R0] [CVec N])
    (σ : ℝ) (y : Space) (radius b curvature : ℝ)
    (checks : SecantChecks ((secantReferenceArgs s).pipeMaps m) w σ y radius b curvature) :
    SecantChecks m (ReductionView.referenceData s.base s.model w) σ y radius b curvature := by
  intro h hh ε he
  have pass := checks h hh ε he
  simpa only [pipeMaps_eval, secantReferenceArgs_eval] using pass

/-- All three derivative checks retain the original cumulative reference and
use the same cell data as the reduction. Bounds are stated at the sampled point. -/
theorem referenceSecantBounds
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        DifferentiableKeys (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J)
    (s : Layout n width c nE nM) (w : (certificate s).witness) (reps : Finset Harmonic)
    (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (q : Fin (parameters s) → ℝ) (ξ : Harmonic) (σ : ℝ) (y : Space)
    (radius gradCurvature vortCurvature physicalCurvature : ℝ) (hr : 0 < radius) :
    let d := decodedData s w.val reps D count B
    SecantChecks (modalGradientIncrements s ξ) w.val σ y radius ((d.bounds q).ampGradW ξ y) gradCurvature →
    SecantChecks (modalCurlIncrements s ξ) w.val σ y radius ((d.bounds q).ampVort ξ y) vortCurvature →
    SecantChecks (physicalCurlIncrements s) w.val σ y radius ((d.bounds q).supVort y) physicalCurvature →
    Coercive.gradAmp (gradField d.given) ξ σ y ≤ (d.bounds q).ampGradW ξ y ∧
      Coercive.vortAmp (gradField d.given) ξ σ y ≤ (d.bounds q).ampVort ξ y ∧
      ‖curlVec (fderiv ℝ (d.given σ) y)‖ ≤ (d.bounds q).supVort y := by
  intro d grad vort phys
  let t := s.base.base.base
  let ref := secantReferenceWitness s w
  let W := (ReferenceInstantiation.decodedData t ref.val reps D count).given
  have same : d.given = W := rfl
  rw [same]
  have h := referenceModalSecantBounds t ref reps D count (referenceModes_of_witness modes agree t ref reps D count)
    (regular _ _ (fieldWitness t ref)) ξ σ y radius ((d.bounds q).ampGradW ξ y) ((d.bounds q).ampVort ξ y)
    gradCurvature vortCurvature hr (fun z i => referenceVelocityMap_modeVel agree velocity t ref reps D count ξ σ z i)
    (from_cumulative_check s w.val _ σ y radius _ gradCurvature grad)
    (from_cumulative_check s w.val _ σ y radius _ vortCurvature vort)
  exact ⟨h.1,h.2,referencePhysicalCurlSecantBound agree t ref reps D count (regular _ _ (fieldWitness t ref))
    σ y radius ((d.bounds q).supVort y) physicalCurvature hr
    (from_cumulative_check s w.val _ σ y radius _ physicalCurvature phys)⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
