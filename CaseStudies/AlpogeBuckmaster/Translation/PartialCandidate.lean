import Translation.DecodedCoercivity
import Translation.ProfileInstantiation
import Translation.RowActuators
import Translation.RowInstance

namespace AlpogeBuckmaster.Translation.RowActuators
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
noncomputable section

/-- The shift table in the packed candidate that also supplies the rows and actuators. -/
def shiftTable (s : Layout n) (w : Tensor (Data s)) := RowShift.shiftData s.rowShift (rowData s w)

/-- Fill the translated fields of `D` from one candidate. The remaining dependent
cell data come from the ambient data on the same number of cells. -/
def partialData (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :=
  let v := shiftTable s w
  let rows := RowInstance.withRowData s.rowShift (rowData s w) D count
  let actuators := ActuatorSupport.withActuators (supportLayout s) w rows F
  ShiftEnclosure.withProfileData s.rowShift.shift v
    (ShiftEnclosure.withCoercivityData s.rowShift.shift v actuators)

/-- The two coercivity bounds, shift bounds, profile, actuator support and row
instance refer to the very same paper data. The cap, mesh, envelope, radius and
shape coefficients are all projections of the same finite witness. -/
theorem partialCandidate_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    let d := partialData s w.val D count F
    let v := shiftTable s w.val
    let p := ShiftEnclosure.decodeProfile s.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.rowShift.shift v N
    d.azimuthOrder = 19 ∧
    Instance.IsRowInstance d (RowInstance.weightCap s.rowShift (rowData s w.val)) ∧
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (supportLayout s) w.val F)
      (ActuatorSupport.supportRadius (supportLayout s) w.val) ∧
    IsProfileShapeEntry d p ∧ ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin := by
  let rows := RowInstance.withRowData s.rowShift (rowData s w.val) D count
  let a := ActuatorSupport.withActuators (supportLayout s) w.val rows F
  let v := shiftTable s w.val
  let c := ShiftEnclosure.withCoercivityData s.rowShift.shift v a
  have hr := RowInstance.isRowInstance_of_witness s.rowShift (rowInstanceWitness s w) D count
  have ha := actuator_support regularity s w rows F rfl
  have hc := RowShift.coercivity_bounds s.rowShift (rowShiftWitness s w) a N
  have hp := ShiftEnclosure.profileShapeEntry_shiftNumbersBounded_of_witness regularity agree
    s.rowShift.shift (RowShift.shiftWitness s.rowShift (rowShiftWitness s w)) c
  refine ⟨rfl, ?_, ?_, hp.1, hp.2, hc⟩
  · exact ⟨hr.values, hr.rowField_eq, hr.rowWeight_eq, hr.coercivity_pos, hr.rowBound_nonneg, hr.rowBound_ge⟩
  · exact ⟨ha.actuator_eq, ha.actuatorParams_valid, ha.actuators_valid, ha.edge_break, ha.radius_le, ha.mesh_covers⟩

end
end AlpogeBuckmaster.Translation.RowActuators
