import UpstreamFourierCheck

namespace AlpogeBuckmaster.Translation.FourierReference

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape

/-- The pinned physical expansion supplies the complete set of wave and
symmetry identities used by the cell-calculus checks. -/
theorem witness_cellFourier (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) :
    let P := ProfileField.shapeParams c rs w.val
    let D := (ProfileField.givenJets c rs w.val).model
    ConjugateKeys P D ∧ FlipKeys P D ∧ ExactModes P D ∧ HessianWaves P D := by
  intro P D
  obtain ⟨_, conjugate, flip⟩ := witness_velocitySymmetries c rs w
  have model : IsTimeFieldData D :=
    ProfileField.givenJets_model_valid _ (ProfileField.isGivenJetData_of_witness c rs w)
  exact ⟨conjugate, flip, witness_exactModes c rs w,
    Internal.SecondDerivExpand.secondDeriv_integrand P D model⟩

/-- info: 'AlpogeBuckmaster.Translation.FourierReference.witness_cellFourier' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witness_cellFourier

end AlpogeBuckmaster.Translation.FourierReference
