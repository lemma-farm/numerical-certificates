import Translation.DecodedProfileEval

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem ProfileField
noncomputable section

/-- Install the canonical Hessian and the pin pairings of the DSL profile,
alongside the shift data and the decoded azimuthal order. -/
def withProfileData (s : Layout) (w : Tensor (Data s))
    (D : CellLayerData s.chart.parameters C nE nM) : CellLayerData s.chart.parameters C nE nM :=
  let R := decodeProfile s w
  withShiftData s w
    {D with
      azimuthOrder := R.params.azimuthOrder
      cert := {D.cert with
        profileSecondDeriv := R.secondDeriv
        target := fun q i => pinValue (D.cert.pin i) (fun σ y => fderiv ℝ (familyAt s w q σ) y)}}

/-- The profile shape and shift conditions hold for the same decoded data.
The Hessian is the paper's canonical field, while the shift bounds come from
the finite certificate. -/
theorem profileShapeEntry_shiftNumbersBounded_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : Chart) (rs : List Member) (v : (ProfileField.certificate c rs).witness),
      AgreesWithPaper c rs v.val)
    (s : Layout) (w : (certificate s).witness) (D : CellLayerData s.chart.parameters C nE nM) :
    IsProfileShapeEntry (withProfileData s w.val D) (decodeProfile s w.val) ∧
    ShiftNumbersBounded (withProfileData s w.val D) (decodeProfile s w.val) (decodeShift s w.val) := by
  let v := familyWitness s w
  have profile := decodeProfile_field_eq s w.val
    (agree _ _ (centreWitness _ _ _ s.arity v))
    (fun j => agree _ _ (tangentWitness _ _ _ s.arity v j))
  obtain ⟨params,step,centreOrigin,tangentOrigin⟩ := decodeProfile_shapes s w
  obtain ⟨centre,tangent⟩ := decodeAffine_jets s.chart s.centre s.tangents s.arity v
  refine ⟨?_, shiftNumbersBounded_of_profile s w _ _ (fun q _ => profile q)⟩
  exact {
    params_valid := params
    step_valid := step
    centre_valid := regularity _ centre
    centreOrigin_valid := centreOrigin
    tangent_valid := fun i => regularity _ (tangent (i.cast s.arity.symm))
    tangentOrigin_valid := tangentOrigin
    azimuth_eq := rfl
    profile_eq := fun q => (profile q).symm
    profileSecondDeriv_eq := fun _ => rfl
    target_eq := fun _ _ => rfl }

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
