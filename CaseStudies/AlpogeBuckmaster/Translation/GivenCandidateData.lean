import Translation.CellConstants
import Translation.GivenInstantiation
import Translation.ShapeCandidate

namespace AlpogeBuckmaster.Translation.GivenCandidate
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open RowActuators (Layout)
open private withReferenceHess from Translation.GivenInstantiation
noncomputable section

abbrev CellData (s : Layout n) := ShapeCandidate.Data s

def shape (s : Layout n) (w : Tensor (CellData s)) :
    GivenShapeEntry s.rowShift.shift.chart.parameters :=
  RowActuators.givenShape s (ShapeCandidate.baseData s w)

def instanceData (s : Layout n) (w : Tensor (CellData s))
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) :
    Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM :=
  RowActuators.withActuatorModes (shape s w)
    { X with rowWeightMax := RowInstance.weightCap s.rowShift (RowActuators.rowData s (ShapeCandidate.baseData s w)) }

def decodedData (s : Layout n) (w : Tensor (CellData s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    CellLayerData s.rowShift.shift.chart.parameters C nE nM :=
  let f := shape s w
  ShapeCandidate.decodedData s w reps {D with givenHess := knotZeroHess f.params f.model} count f

attribute [local irreducible] ShapeCandidate.baseData ShapeCandidate.shapeData
  RowActuators.shiftTable ShapeValues.shiftData ShiftEnclosure.referenceAt

private theorem labels_eq (s : Layout n) (w : Tensor (CellData s)) :
    ShapeValues.referenceHarmonics s.rowShift.shift (ShapeCandidate.shapeData s w) =
      harmonicsOf ProfileKey.azimuthOrder (shape s w).model := by
  unfold ShapeValues.referenceHarmonics
  rw [ShapeCandidate.shift_eq]
  rfl

private theorem same_shape_ambient (t : ShiftEnclosure.Layout) (u : Tensor (ShapeValues.Data t))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData t.chart.parameters C nE nM)
    (F : GivenShapeEntry t.chart.parameters)
    (labels : ShapeValues.referenceHarmonics t u = harmonicsOf ProfileKey.azimuthOrder F.model) :
    ShapeValues.withShapeValues t u reps {D with givenHess := knotZeroHess F.params F.model} =
      withReferenceHess (ShapeValues.withShapeValues t u reps D) F := by
  simp only [ShapeValues.withShapeValues, withReferenceHess, labels]
  rfl

private theorem decodedData_eq (s : Layout n) (w : Tensor (CellData s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    decodedData s w reps D count =
      RowActuators.givenData s (ShapeCandidate.baseData s w)
        (ShapeValues.withShapeValues s.rowShift.shift (ShapeCandidate.shapeData s w) reps D) count := by
  let f := shape s w
  let t := s.rowShift.shift
  let v := ShapeCandidate.shapeData s w
  let A := ShapeValues.withShapeValues t v reps {D with givenHess := knotZeroHess f.params f.model}
  let B := withReferenceHess (ShapeValues.withShapeValues t v reps D) f
  have same : A = B := same_shape_ambient t v reps D f (labels_eq s w)
  let install (a : {A : CellLayerData t.chart.parameters C nE nM // A.mesh.count = n}) :=
    RowActuators.partialData s (ShapeCandidate.baseData s w) a.val a.property f
  change install ⟨A, count⟩ = install ⟨B, count⟩
  exact congrArg install (Subtype.ext same)

def Holds (s : Layout n) (w : Tensor (CellData s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (S : ScaledJetData) : Prop :=
    let d := decodedData s w reps D count
    let x := instanceData s w X
    let f := shape s w
    let b := ShapeCandidate.baseData s w
    let v := RowActuators.shiftTable s b
    let p := ShiftEnclosure.decodeProfile s.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.rowShift.shift v N
    IsScaledJetEntry d x f S ∧ CellConstants.Holds d x.rowWeightMax ∧ d.azimuthOrder = 19 ∧
    Instance.IsRowInstance d x.rowWeightMax ∧
    ActuatorSupportFacts d f (ActuatorSupport.supportRadius (RowActuators.supportLayout s) b) ∧
    ShapeValuesFacts d ∧ IsProfileShapeEntry d p ∧ ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin

/-- The scaled reference, fixed constants, and the four outer shape, shift and
coercivity conditions use the same paper data and the same reference table. -/
theorem of_cell_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (CellConstants.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (S : ScaledJetData) (scaled : IsScaledJetData S) (scaled_model : (shape s w.val).model = S.toJets.model) :
    Holds s w.val reps D count X N S := by
  unfold Holds
  intro d x f b v p ν
  let D' := {D with givenHess := knotZeroHess f.params f.model}
  let X' := {X with rowWeightMax := RowInstance.weightCap s.rowShift (RowActuators.rowData s b)}
  let cell := CellConstants.shapeWitness s w
  have hb : (ShapeCandidate.baseWitness s cell).val = b := rfl
  let base : (RowActuators.certificate s).witness := ⟨b, hb ▸ (ShapeCandidate.baseWitness s cell).property⟩
  let A := ShapeValues.withShapeValues s.rowShift.shift (ShapeCandidate.shapeData s w.val) reps D
  have given := RowActuators.givenShape_of_witness regularity agree s base A count X' S scaled scaled_model
  have entry : IsScaledJetEntry d x f S := by
    change IsScaledJetEntry (decodedData s w.val reps D count) x f S
    rw [decodedData_eq]
    exact given.1
  exact ⟨entry, CellConstants.cellConstants_of_witness s w reps D' count f,
    ShapeCandidate.shapeCandidate_of_witness regularity agree s cell reps D' count f N⟩

end
end AlpogeBuckmaster.Translation.GivenCandidate
