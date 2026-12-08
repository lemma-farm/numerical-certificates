import Translation.InstanceScalarsAnalytic
import Translation.ReductionScalarsStiff

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout parameters)
open private root_aligned from Translation.InstanceScalarsNontrivial
noncomputable section

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

private theorem stiff_fields :
    let E := decodedData s w reps D count B
    let d := (CertificateScalars.installData (shape s) (rawShape s w.val) E).cert
    d.adjointSet = E.cert.adjointSet ∧ d.frame = E.cert.frame ∧ d.scale = E.cert.scale ∧
      d.stiffOffset = E.cert.stiffOffset := by
  let t := (shape s).rowShift.shift
  let a := CertificateScalars.shiftTable (shape s) (rawShape s w.val)
  let b := CertificateScalars.shiftTable (shape s) (ReductionScalars.baseShape s.base (rootWitness s w).val)
  have ab : a = b := congrArg (CertificateScalars.shiftTable (shape s)) (root_aligned s w).symm
  let A := ShiftEnclosure.withParameters t a D.cert
  let C := ShiftEnclosure.withParameters t b D.cert
  change A.adjointSet = C.adjointSet ∧ A.frame = C.frame ∧ A.scale = C.scale ∧
    CertificateScalars.value (shape s) (rawShape s w.val) .stiffOffset =
      CertificateScalars.value (shape s) (rawShape s w.val) .stiffOffset
  dsimp only [A, C]
  rw [ab]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The extra stiff-offset certificate is read on the same projected scalar tensor. -/
theorem stiffOffset
    (u : (ReductionScalarsStiff.certificate s.base).witness)
    (same : u.val = projectedData s w.val) :
    ReductionScalarsStiff.Holds (decodedData s w reps D count B).cert := by
  have checked := ReductionScalarsStiff.stiff_offset s.base u reps (reductionSeed s w D count)
    (reductionSeed_count s w D count) B
  rw [same, projected_install] at checked
  intro q hq
  have h := checked q ((installed_params_eq s w reps D count B).symm ▸ hq)
  obtain ⟨active, frame, scale, cap⟩ := stiff_fields s w reps D count B
  rw [active, frame, scale, cap] at h
  exact h

end

end
end AlpogeBuckmaster.Translation.InstanceScalars
