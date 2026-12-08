import Translation.ReferenceInstantiationData
import Translation.InstantiationCandidate
import Translation.ScaledReference

namespace AlpogeBuckmaster.Translation.ReferenceInstantiation
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem
open InstantiationCandidate (Layout)
noncomputable section

def decodeScaled (s : Layout n) (w : Tensor (Data s)) : ScaledJetData :=
  ScaledReference.decode (chart s) (members s) (scaledData s w)

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM :=
  dataWithPressure s w reps D count (InstantiationCandidate.decodePressure s (baseData s w))

set_option maxHeartbeats 1000000 in
/-- The complete given-shape clause and the instantiation facts refer to
the same cell data and one packed candidate. -/
theorem referenceInstantiation_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.base.base.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers) :
    let d := decodedData s w.val reps D count
    let x := instanceData s w.val X
    (∃ F S Hs, IsScaledJetEntry d x F S ∧ ActuatorSupportFacts d F Hs) ∧
    InstantiationCandidate.Facts s (baseData s w.val) d (shape s w.val) N
      (InstantiationCandidate.decodePressure s (baseData s w.val)) := by
  intro d x
  let b := baseData s w.val
  let f := shape s w.val
  let pr := InstantiationCandidate.decodePressure s b
  let S := decodeScaled s w.val
  let base : (InstantiationCandidate.certificate s).witness := ⟨b, (baseWitness s w).property⟩
  have facts : InstantiationCandidate.Facts s b d f N pr :=
    InstantiationCandidate.instantiationCandidate_of_witness regularity agree s base reps
      {D with givenHess := knotZeroHess f.params f.model} count f N
  obtain ⟨valid,same⟩ := ScaledReference.sound (chart s) (members s)
    (referenceData s w.val) (scaledData s w.val) (scaled_pass s w)
  have given : IsScaledJetEntry d x f S := given_shape_of_scaled regularity agree s w reps D count X N pr S valid same
  let v := ShapeCandidate.baseData (rowLayout s) (cellData s w.val)
  exact ⟨⟨f,S,ActuatorSupport.supportRadius (RowActuators.supportLayout (rowLayout s)) v,given,facts.actuators⟩,facts⟩

end
end AlpogeBuckmaster.Translation.ReferenceInstantiation
