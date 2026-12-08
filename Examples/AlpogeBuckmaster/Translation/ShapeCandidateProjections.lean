import Translation.PartialCandidate
import Translation.ShapeValues

namespace AlpogeBuckmaster.Translation
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape

/-- Installing rows, profiles, actuators and coercivity leaves the period,
weight function and harmonic data of the ambient candidate available verbatim. -/
theorem RowActuators.partialData_shapeFields (s : RowActuators.Layout n) (w : Tensor (RowActuators.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    let d := RowActuators.partialData s w D count F
    d.cert.weight = ShiftEnclosure.packedEntry (RowActuators.shiftTable s w) 0 ScalarField.weight.column ∧
    d.cert.period = D.cert.period ∧ d.cert.weightFn = D.cert.weightFn ∧ d.givenLabels = D.givenLabels ∧
    ∀ q, (d.bounds q).harmonics = (D.bounds q).harmonics :=
  by
    simp only [RowActuators.partialData, ShiftEnclosure.withProfileData, ShiftEnclosure.withShiftData,
      ShiftEnclosure.withParameters, ShiftEnclosure.withCoercivityData, ActuatorSupport.withActuators,
      RowInstance.withRowData, and_self, implies_true]

theorem ShapeValues.withShapeValues_weight (s : ShiftEnclosure.Layout) (v : Tensor (ShapeValues.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.chart.parameters C nE nM) :
    (ShapeValues.withShapeValues s v reps D).cert.weight =
      ShiftEnclosure.packedEntry (ShapeValues.shiftData s v) 0 ScalarField.weight.column := rfl

end AlpogeBuckmaster.Translation
