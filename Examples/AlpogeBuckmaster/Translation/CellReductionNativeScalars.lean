import Translation.InstanceDataReductionNativeReplay
import Translation.InstanceScalarsNontrivial

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open private certificateData scalar from Translation.InstanceDataReductionNativeData
open private root_aligned from Translation.InstanceScalarsNontrivial
noncomputable section

private structure ScalarFields (d : ExtendedCertificateData k) (v : ScalarField → ℝ) : Prop where
  weightMax : d.weightMax = v .weightMax
  multiplierWeight : d.multiplierWeight = v .multiplierWeight
  coerciveTotal : d.coerciveTotal = v .coerciveTotal
  actuatorBound : d.actuatorBound = v .actuatorBound
  modelFormBound : d.modelFormBound = v .modelFormBound
  formBound : d.formBound = v .formBound
  sizeBound : d.sizeBound = v .sizeBound
  supBound : d.supBound = v .supBound
  twist : d.twist = CertificateScalars.decodeTwist (v .twist)
  periodMax : d.periodMax = v .periodMax
  defectMax : d.defectMax = v .defectMax
  stiffOffset : d.stiffOffset = v .stiffOffset

private theorem updateScalars_eq {D : CellLayerData k C e m} {v : ScalarField → ℝ}
    (h : ScalarFields D.cert v) : {D with cert := CertificateScalars.withScalars v D.cert} = D := by
  unfold CertificateScalars.withScalars
  rw [← h.weightMax, ← h.multiplierWeight, ← h.coerciveTotal, ← h.actuatorBound, ← h.modelFormBound,
    ← h.formBound, ← h.sizeBound, ← h.supBound, ← h.twist, ← h.periodMax, ← h.defectMax, ← h.stiffOffset]

private theorem shapeTable_eq (s : Layout n width c e m) (v : (InstanceScalars.certificate s).witness) :
    CertificateScalars.shiftTable (InstanceScalars.shape s) (InstanceScalars.rawShape s v.val) =
      shift s (InstanceScalars.instanceWitness s v).val := by
  rw [← root_aligned s v]
  rfl

set_option maxHeartbeats 750000 in
private theorem seedScalars (s : Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (O : OffsetExpansionEntry (parameters s)) :
    ScalarFields (certificateData s a w O) (scalar s (a.data w)) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change ShiftEnclosure.packedEntry
    (FrozenEnclosureCandidate.shiftTable s.base.base (ReductionAdjoint.baseData s.base (root s (a.data w))))
      0 ScalarField.modelFormBound.column = _
  rw [FrozenEnclosureCandidate.shiftTable_eq]
  rfl

/-- The native seed already installs the scalar columns carried by the
cumulative instance witness. -/
theorem ambientData_eq (s : Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (v : (InstanceScalars.certificate s).witness)
    (samePrefix : (InstanceScalars.instanceWitness s v).val = a.data w)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (parameters s)) :
    CertificateScalars.ambientData (InstanceScalars.shape s) (InstanceScalars.rawShape s v.val)
      (decodedData s a w reps O) = decodedData s a w reps O := by
  have scalars : CertificateScalars.value (InstanceScalars.shape s) (InstanceScalars.rawShape s v.val) =
      scalar s (a.data w) := by
    unfold CertificateScalars.value
    rw [shapeTable_eq, samePrefix]
  unfold CertificateScalars.ambientData
  rw [scalars]
  exact updateScalars_eq (seedScalars s a w O)

attribute [local irreducible] Reduction.decodedData Native.decodedData

private theorem replay_congr (s : Layout n width c e m) (u : Tensor (Reduction.Data s))
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s))
    {D E : CellLayerData (parameters s) (Fin c) e m}
    (countD : D.mesh.count = n) (countE : E.mesh.count = n) (same : D = E) :
    Reduction.decodedData s u reps D countD B = Reduction.decodedData s u reps E countE B := by
  cases same
  rfl

set_option maxHeartbeats 850000 in
/-- The scalar replay and the native replay use an identical layer. -/
theorem scalar_replay_eq (s : Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (v : (InstanceScalars.certificate s).witness)
    (samePrefix : (InstanceScalars.instanceWitness s v).val = a.data w)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    InstanceScalars.decodedData s v reps (decodedData s a w reps B.offset)
      (mesh_count s a w reps B.offset) B = replayData s a w reps B := by
  unfold InstanceScalars.decodedData replayData
  rw [samePrefix]
  let D := decodedData s a w reps B.offset
  let E := CertificateScalars.ambientData (InstanceScalars.shape s) (InstanceScalars.rawShape s v.val) D
  let count : D.mesh.count = n := mesh_count s a w reps B.offset
  have same : E = D := ambientData_eq s a w v samePrefix reps B.offset
  exact replay_congr s (a.data w) reps B (D := E) (E := D) count count same

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
