import Translation.ReductionScalarsCore

namespace AlpogeBuckmaster.Translation.ReductionScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem CertReduction MeasureTheory
open ReductionAdjoint (Layout parameters)
open scoped ENNReal
noncomputable section

private theorem reductionProfile (s : InstantiationCandidate.Layout n)
    (w : Tensor (ReductionCandidate.Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (ReductionCandidate.parameters s) C nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (ReductionCandidate.parameters s)) :
    (ReductionCandidate.decodedData s w reps D count B).cert.profile =
      ShiftEnclosure.familyAt s.base.base.rowShift.shift (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w)) :=
  rfl

private theorem affinePeriod (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionCandidate.parameters s) C nE nM)
    (count : D.mesh.count = n) (B : ReductionEntries (ReductionCandidate.parameters s)) :
    (ReductionCandidate.decodedData s w reps D count B).cert.period =
      ShapeValues.periodAt s.base.base.rowShift.shift (LinkedInstantiation.freqTable s (ReductionCandidate.core s w)) := by
  let c := ReductionCandidate.links s w
  let A := ReferenceInstantiation.dataWithPressure s (ReductionCandidate.reference s w) reps D count
    (InstantiationCandidate.decodePressure s (ReductionCandidate.core s w))
  exact funext (AdjointLinks.period_withAffine _ _ c B.offset A)

section
variable (s : Layout n) (w : Tensor (ReductionScalars.Data s)) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) C nE nM) (count : D.mesh.count = n) (B : ReductionEntries (parameters s))

theorem profile_shared :
    (coreData s w reps D count B).cert.profile =
      ShiftEnclosure.familyAt (shape s).rowShift.shift (CertificateScalars.shiftTable (shape s) (shapeData s w)) := by
  rw [coreData_eq]
  have h := reductionProfile s.base.base (ReductionAdjoint.reductionData s (baseData s w)) reps
    (reductionAmbient s w D count) (reductionAmbient_count s w D count) (reductionEntries s w B)
  exact h.trans (congrArg (fun u => ShiftEnclosure.familyAt (shape s).rowShift.shift
    (CertificateScalars.shiftTable (shape s) u)) (shapeData_eq s w).symm)

/-- Both affine-period presentations read the same frequency coefficients. -/
theorem period_shared :
    (coreData s w reps D count B).cert.period =
      ShapeValues.periodAt (shape s).rowShift.shift (ShapeCandidate.shapeData (shape s) (shapeData s w)) := by
  let t := s.base.base
  let v := ReductionAdjoint.reductionData s (baseData s w)
  have right : LinkedInstantiation.freqTable t (ReductionCandidate.core t v) =
      ShapeCandidate.shapeData (shape s) (shapeData s w) :=
    congrArg (ShapeCandidate.shapeData (shape s)) (shapeData_eq s w).symm
  rw [← right, coreData_eq]
  exact affinePeriod t v reps (reductionAmbient s w D count) (reductionAmbient_count s w D count)
    (reductionEntries s w B)

/-- Installing the scalar block preserves the actual decoded defect. -/
theorem defect_shared :
    (decodedData s w reps D count B).cert.defect = (coreData s w reps D count B).cert.defect :=
  CertificateScalars.installedDefect_eq (shape s) (shapeData s w) (coreData s w reps D count B)
    (profile_shared s w reps D count B) (period_shared s w reps D count B)


end
end
end AlpogeBuckmaster.Translation.ReductionScalars
