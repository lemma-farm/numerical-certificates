import UpstreamFieldCheck
import Translation.OffsetEnclosureSpatialSound

namespace AlpogeBuckmaster.Translation.OffsetEnclosure

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak

/-- Moving the phase preserves the conjugation and reflection identities
used by the Cartesian derivative evaluators at every parameter. -/
theorem profileSymmetries_checked : ProfileSymmetries := by
  intro c rs w q P D
  have hD : IsTimeFieldData D :=
    ProfileField.givenJets_model_valid _ (ProfileField.isGivenJetData_of_witness c rs w)
  refine ⟨fun k hk σ y => keyConjugate P D k σ y hD hk, ?_⟩
  intro k hk σ y i
  have hf := congrFun (keyFlip_holds P D k σ (flipPoint y) hD hk) i
  rw [ProfileField.flipPoint_involutive y] at hf
  fin_cases i <;> simpa [flipVec, frameSign] using hf

/-- info: 'AlpogeBuckmaster.Translation.OffsetEnclosure.profileSymmetries_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms profileSymmetries_checked

end AlpogeBuckmaster.Translation.OffsetEnclosure
