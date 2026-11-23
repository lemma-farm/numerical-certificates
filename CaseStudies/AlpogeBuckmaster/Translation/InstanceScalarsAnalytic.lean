import Translation.InstanceScalarsProjection
import Translation.InstanceScalarsNontrivial
import Translation.ReductionScalarsDefect

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open private root_aligned from Translation.InstanceScalarsNontrivial
noncomputable section

/-- The projected scalar candidate retains the full instance's model, weights and symmetry seed. -/
def reductionSeed (s : Layout n width c e m) (w : (certificate s).witness)
    (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n) :=
  InstanceData.Reduction.ambient s (instanceWitness s w).val D count

theorem reductionSeed_count (s : Layout n width c e m) (w : (certificate s).witness)
    (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n) :
    (reductionSeed s w D count).mesh.count = n := count

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

attribute [local irreducible] ReductionAdjoint.decodedData

/-- The projected scalar reduction and the full instance decode the same core on the instance's seed. -/
theorem projected_core :
    ReductionScalars.coreData s.base (projectedData s w.val) reps (reductionSeed s w D count) (reductionSeed_count s w D count) B =
      decodedData s w reps D count B := by
  unfold ReductionScalars.coreData decodedData InstanceData.Reduction.decodedData
  rw [projected_base, projected_shape]
  rfl

attribute [local semireducible] ReductionAdjoint.decodedData

theorem projected_install :
    ReductionScalars.decodedData s.base (projectedData s w.val) reps (reductionSeed s w D count) (reductionSeed_count s w D count) B =
      CertificateScalars.installData (shape s) (rawShape s w.val) (decodedData s w reps D count B) := by
  unfold ReductionScalars.decodedData
  rw [projected_shape, projected_core]

theorem profile_shared :
    (decodedData s w reps D count B).cert.profile =
      ShiftEnclosure.familyAt (shape s).rowShift.shift (CertificateScalars.shiftTable (shape s) (rawShape s w.val)) := by
  rw [← projected_core]
  have h := ReductionScalars.profile_shared s.base (projectedData s w.val) reps
    (reductionSeed s w D count) (reductionSeed_count s w D count) B
  rw [projected_shape] at h
  exact h

theorem period_shared :
    (decodedData s w reps D count B).cert.period =
      ShapeValues.periodAt (shape s).rowShift.shift (ShapeCandidate.shapeData (shape s) (rawShape s w.val)) := by
  rw [← projected_core]
  have h := ReductionScalars.period_shared s.base (projectedData s w.val) reps
    (reductionSeed s w D count) (reductionSeed_count s w D count) B
  rw [projected_shape] at h
  exact h

theorem installed_defect_eq :
    (CertificateScalars.installData (shape s) (rawShape s w.val)
      (decodedData s w reps D count B)).cert.defect = (decodedData s w reps D count B).cert.defect :=
  CertificateScalars.installedDefect_eq (shape s) (rawShape s w.val) _
    (profile_shared s w reps D count B) (period_shared s w reps D count B)

theorem installed_params_eq :
    (CertificateScalars.installData (shape s) (rawShape s w.val)
      (decodedData s w reps D count B)).cert.params = (decodedData s w reps D count B).cert.params := by
  let t := (shape s).rowShift.shift
  let a := ReductionScalars.baseShape s.base (rootWitness s w).val
  change (ShiftEnclosure.withParameters t (CertificateScalars.shiftTable (shape s) (rawShape s w.val)) D.cert).params =
    (ShiftEnclosure.withParameters t (CertificateScalars.shiftTable (shape s) a) D.cert).params
  exact congrArg (fun x => (ShiftEnclosure.withParameters t (CertificateScalars.shiftTable (shape s) x) D.cert).params)
    (root_aligned s w).symm

theorem targetGap_eq_zero (q : Fin (parameters s) → ℝ) :
    (decodedData s w reps D count B).cert.targetGap q = 0 := by
  funext i
  unfold ExtendedCertificateData.targetGap
  exact sub_self _

end

end
end AlpogeBuckmaster.Translation.InstanceScalars
