import Translation.PartialCandidate

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation ProfileField
open private query from Auxiliary.ShiftFields
noncomputable section

def referenceParams (s : Layout) (w : Tensor (Data s)) : ShapeParams :=
  shapeParams (refC s) s.refMembers (referenceData s w)

def referenceJets (s : Layout) (w : Tensor (Data s)) : GivenJetData :=
  givenJets (refC s) s.refMembers (referenceData s w)

/-- At zero parameters the moved phase is the base phase. The certified
reference subtable is the one used by the shift evaluator. -/
theorem referenceAt_eq (s : Layout) (w : Tensor (Data s))
    (agree : AgreesWithPaper (refC s) s.refMembers (referenceData s w)) :
    referenceAt s w = shapeInfoField (referenceParams s w) (referenceJets s w).model := by
  let c := refC s
  let v := referenceData s w
  have base : movedShapeParams c s.refMembers v (fun _ => 0) = referenceParams s w := by
    simp [movedShapeParams, movedParams, phaseRate, referenceParams, c, v]
  funext σ y
  ext i
  have h := agree (fun _ => 0) σ y i
  change _ = shapeInfoField (movedShapeParams c s.refMembers v (fun _ => 0))
    (referenceJets s w).model σ y i at h
  rw [base] at h
  change ((referenceField s).eval (query s w (fun _ => 0) σ y)).get .here (vecCoord i) = _
  rw [referenceField, TensorMap.pipeMaps_eval]
  exact h

end
end AlpogeBuckmaster.Translation.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.RowActuators
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
noncomputable section

/-- The reference and all compact actuators come from the shared candidate. -/
def givenShape (s : Layout n) (w : Tensor (Data s)) :
    GivenShapeEntry s.rowShift.shift.chart.parameters :=
  let v := shiftTable s w
  ActuatorSupport.shapeEntryFromReference (supportLayout s) w
    (ShiftEnclosure.referenceParams s.rowShift.shift v) (ShiftEnclosure.referenceJets s.rowShift.shift v).model

def withActuatorModes (F : GivenShapeEntry k) (X : Instance.InstanceData k C nE nM) :
    Instance.InstanceData k C nE nM :=
  { X with actuatorModes := fun i => labelsOf (F.actuators i) }

private def withReferenceHess (D : CellLayerData k C nE nM) (F : GivenShapeEntry k) :
    CellLayerData k C nE nM :=
  { D with
    givenHess := knotZeroHess F.params F.model
    givenLabels := harmonicsOf ProfileKey.azimuthOrder F.model }

/-- Install the reference Hessian and its harmonic labels alongside the data
already decoded by the partial candidate. -/
def givenData (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :=
  let f := givenShape s w
  partialData s w (withReferenceHess D f) count f

private theorem harmonics_neg (m : ℕ) (model : TimeFieldData) (valid : IsTimeFieldData model)
    {β : ℤ × ℤ} (h : β ∈ harmonicsOf m model) : -β ∈ harmonicsOf m model := by
  obtain ⟨κ, hk, rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨κ.negKey, (valid.keys_neg κ).mp hk, ?_⟩
  obtain ⟨⟨a,b⟩, j⟩ := κ
  apply Prod.ext
  · simp [labelHarmonic, labelTime, FieldKey.negKey]
    ring
  · simp [labelHarmonic, labelAzimuth, FieldKey.negKey]

attribute [local irreducible] ShiftEnclosure.referenceData ShiftEnclosure.referenceAt
  ProfileField.givenJets RowShift.shiftData rowData

/-- The reference model, Hessian, harmonics and actuator modes are decoded
from the candidate. The scaled-to-ordinary jet comparison concerns the
reference model before Cartesian evaluation. -/
theorem givenShape_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (S : ScaledJetData)
    (scaled : IsScaledJetData S)
    (scaled_model : (ShiftEnclosure.referenceJets s.rowShift.shift (shiftTable s w.val)).model = S.toJets.model) :
    let d := givenData s w.val D count
    let f := givenShape s w.val
    IsScaledJetEntry d (withActuatorModes f X) f S ∧
    ActuatorSupportFacts d f (ActuatorSupport.supportRadius (supportLayout s) w.val) := by
  let v := shiftTable s w.val
  let shift := RowShift.shiftWitness s.rowShift (rowShiftWitness s w)
  let ref := ShiftEnclosure.referenceWitness s.rowShift.shift shift
  let f := givenShape s w.val
  let d := givenData s w.val D count
  let base := withReferenceHess D f
  let rows := RowInstance.withRowData s.rowShift (rowData s w.val) base count
  have actuators := actuator_support regularity s w rows f rfl
  have support : ActuatorSupportFacts d f (ActuatorSupport.supportRadius (supportLayout s) w.val) := by
    constructor
    · intro i
      rfl
    · exact actuators.actuatorParams_valid
    · exact actuators.actuators_valid
    · exact actuators.edge_break
    · exact actuators.radius_le
    · intro p hp
      rw [show d.mesh = rows.mesh from rfl]
      exact actuators.mesh_covers p hp
  have referenceValid : IsTimeFieldData f.model := regularity (ShiftEnclosure.referenceJets s.rowShift.shift v)
    (ProfileField.isGivenJetData_of_witness _ _ ref)
  refine ⟨?_, support⟩
  exact {
    jets := scaled
    model_eq := scaled_model
    params_valid := ProfileField.shapeParams_valid _ _ ref
    actuatorParams_valid := support.actuatorParams_valid
    actuators_valid := support.actuators_valid
    azimuth_eq := rfl
    actuatorAzimuth_eq := fun _ => rfl
    given_eq := ShiftEnclosure.referenceAt_eq s.rowShift.shift v (agree _ _ ref)
    givenHess_eq := rfl
    labels_cover := by intro _ h; exact h
    labels_symm := fun _ h => harmonics_neg _ _ referenceValid h
    actuator_eq := support.actuator_eq
    actuatorModes_eq := fun _ => rfl }

/-- The given-shape entry and all existing row, profile, shift and coercivity
facts hold on the same decoded paper data. -/
theorem givenCandidate_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (S : ScaledJetData) (scaled : IsScaledJetData S)
    (scaled_model : (ShiftEnclosure.referenceJets s.rowShift.shift (shiftTable s w.val)).model = S.toJets.model) :
    let d := givenData s w.val D count
    let f := givenShape s w.val
    let v := shiftTable s w.val
    let p := ShiftEnclosure.decodeProfile s.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.rowShift.shift v N
    IsScaledJetEntry d (withActuatorModes f X) f S ∧ d.azimuthOrder = 19 ∧
    Instance.IsRowInstance d (RowInstance.weightCap s.rowShift (rowData s w.val)) ∧
    ActuatorSupportFacts d f (ActuatorSupport.supportRadius (supportLayout s) w.val) ∧
    IsProfileShapeEntry d p ∧ ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin := by
  let f := givenShape s w.val
  exact ⟨(givenShape_of_witness regularity agree s w D count X S scaled scaled_model).1,
    partialCandidate_of_witness regularity agree s w (withReferenceHess D f) count f N⟩

end
end AlpogeBuckmaster.Translation.RowActuators
