import Translation.InstanceScalarsAnalytic
import Translation.InstanceScalarsBounds

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation Breakdown.CertCell.GivenShape
open InstanceData.Reduction (Layout parameters)
open private root_aligned scalar_aligned from Translation.InstanceScalarsNontrivial
open private columns from Translation.InstanceScalarsBounds
noncomputable section

attribute [local irreducible] ShiftEnclosure.packedEntry Region.Mem
  RowActuators.shiftTable


private structure FrameFields (k : ℕ) where
  active : Finset (Fin k)
  radius : Fin k → ℝ
  scale : Fin k → ℝ
  params : Set (Fin k → ℝ)
  frame : Matrix (Fin k) (Fin k) ℝ
  stiffNorm : ℝ

private def frameFields (d : ExtendedCertificateData k) : FrameFields k :=
  ⟨d.adjointSet, d.radius, d.scale, d.params, d.frame, d.stiffNorm⟩

private theorem frame_transfer {a b : ExtendedCertificateData k} (h : CertificateScalars.DomainFrame a)
    (fields : frameFields b = frameFields a) (period : b.period = a.period) (cap : b.periodMax = a.periodMax)
    (twist : b.twist = a.twist) (sym : b.symmetries = a.symmetries) : CertificateScalars.DomainFrame b := by
  have active : b.adjointSet = a.adjointSet := congrArg FrameFields.active fields
  have radius : b.radius = a.radius := congrArg FrameFields.radius fields
  have scale : b.scale = a.scale := congrArg FrameFields.scale fields
  have domain : b.params = a.params := congrArg FrameFields.params fields
  have frame : b.frame = a.frame := congrArg FrameFields.frame fields
  have stiff : b.stiffNorm = a.stiffNorm := congrArg FrameFields.stiffNorm fields
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [active, radius] using h.radius_nonneg
  · simpa only [scale] using h.scale_ne_zero
  · simpa only [domain, period, cap] using h.period_le
  · simpa only [twist, sym] using h.twist_mem
  · simpa only [frame] using h.frame_unit
  · simpa only [active, frame, stiff] using h.stiff_norm

private theorem parameters_frameFields (t : ShiftEnclosure.Layout) (table : Tensor (ShiftEnclosure.Data t))
    (A D : ExtendedCertificateData t.chart.parameters) :
    frameFields (ShiftEnclosure.withParameters t table A) =
      frameFields (ShiftEnclosure.withParameters t table D) := rfl

private theorem linked_frameFields (D : CellLayerData k C e m)
    (c : Tensor (AdjointLinks.Coefficients k)) (O : OffsetExpansionEntry k) :
    frameFields (AdjointLinks.withLinksData D c O).cert = frameFields D.cert := by
  simp only [frameFields, AdjointLinks.withLinksData, Offset.withOffsetData, ExtendedCertificateData.params]

private theorem shift_frameFields (t : ShiftEnclosure.Layout) (table : Tensor (ShiftEnclosure.Data t))
    (D : CellLayerData t.chart.parameters C e m) :
    frameFields (ShiftEnclosure.withShiftData t table D).cert =
      frameFields (ShiftEnclosure.withParameters t table D.cert) := rfl

private theorem profile_frameFields (t : ShiftEnclosure.Layout) (table : Tensor (ShiftEnclosure.Data t))
    (D : CellLayerData t.chart.parameters C e m) :
    frameFields (ShiftEnclosure.withProfileData t table D).cert =
      frameFields (ShiftEnclosure.withParameters t table D.cert) := by
  dsimp only [ShiftEnclosure.withProfileData]
  rw [shift_frameFields]
  exact parameters_frameFields t table _ _

private theorem partial_frameFields (s : RowActuators.Layout n) (w : Tensor (RowActuators.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C e m) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    frameFields (RowActuators.partialData s w D count F).cert =
      frameFields (ShiftEnclosure.withParameters s.rowShift.shift (RowActuators.shiftTable s w) D.cert) := by
  dsimp only [RowActuators.partialData]
  rw [profile_frameFields]
  exact parameters_frameFields _ _ _ _

private theorem installed_frameFields (s : RowActuators.Layout n) (w : Tensor (ShapeCandidate.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C e m) :
    frameFields (CertificateScalars.installData s w D).cert =
      frameFields (ShiftEnclosure.withParameters s.rowShift.shift (CertificateScalars.shiftTable s w) D.cert) :=
  rfl

private theorem installed_symmetries (s : RowActuators.Layout n) (w : Tensor (ShapeCandidate.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C e m) :
    (CertificateScalars.installData s w D).cert.symmetries = D.cert.symmetries := by
  simp only [CertificateScalars.installData, CertificateScalars.withScalars, ShiftEnclosure.withParameters]

section Candidate

variable (s : InstantiationCandidate.Layout n) (r : Tensor (ReductionCandidate.Data s))
  (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionCandidate.parameters s) C e m) (count : D.mesh.count = n)
  (B : ReductionEntries (ReductionCandidate.parameters s))

private abbrev candidateShape :=
  AdjointCandidate.baseData s.base (InstantiationCandidate.baseData s (ReductionCandidate.core s r))

private def candidateData := ReductionCandidate.decodedData s r reps D count B

private def installedCandidate : ExtendedCertificateData (ReductionCandidate.parameters s) :=
  (CertificateScalars.installData s.base.base (candidateShape s r) (candidateData s r reps D count B)).cert

attribute [local irreducible] AppendBlock.baseData AppendBlock.blockData

private theorem candidate_frameFields :
    frameFields (candidateData s r reps D count B).cert = frameFields (installedCandidate s r reps D count B) := by
  unfold installedCandidate
  rw [installed_frameFields]
  conv_lhs => unfold candidateData ReductionCandidate.decodedData
  rw [linked_frameFields]
  let t := s.base.base
  let inst := ReductionCandidate.core s r
  let adj := InstantiationCandidate.baseData s inst
  let shape := candidateShape s r
  let F := ReferenceInstantiation.shape s (ReductionCandidate.reference s r)
  let P := InstantiationCandidate.withPressure {D with givenHess := knotZeroHess F.params F.model}
    (InstantiationCandidate.profile s inst) (InstantiationCandidate.decodePressure s inst)
  let A := AdjointShape.withAdjointData (AdjointCandidate.adjointLayout s.base)
    (AdjointCandidate.adjointData s.base adj) P
  let S := ShapeValues.withShapeValues t.rowShift.shift (ShapeCandidate.shapeData t shape) reps A
  let rows := ShapeCandidate.baseData t shape
  change frameFields (RowActuators.partialData t rows S count F).cert = _
  exact (partial_frameFields t rows S count F).trans
    (parameters_frameFields t.rowShift.shift (RowActuators.shiftTable t rows) S.cert
      (candidateData s r reps D count B).cert)

end Candidate

private theorem reduction_frameFields (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionScalars.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionAdjoint.parameters s) C e m)
    (count : D.mesh.count = n) (B : ReductionEntries (ReductionAdjoint.parameters s)) :
    frameFields (ReductionScalars.coreData s w reps D count B).cert =
      frameFields (ReductionScalars.decodedData s w reps D count B).cert := by
  let t := s.base.base
  let r := ReductionAdjoint.reductionData s (ReductionScalars.baseData s w)
  let seed := ReductionScalars.reductionAmbient s w D count
  let seedCount := ReductionScalars.reductionAmbient_count s w D count
  let entries := ReductionScalars.reductionEntries s w B
  have shape_eq : ReductionScalars.shapeData s w = candidateShape t r :=
    ReductionScalars.shapeData_eq s w
  rw [ReductionScalars.decodedData, ReductionScalars.coreData_eq, shape_eq]
  exact candidate_frameFields t r reps seed seedCount entries

private theorem shared_frameFields (s : Layout n width c e m) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let d := decodedData s w reps D count B
    frameFields d.cert = frameFields (CertificateScalars.installData (shape s) (rawShape s w.val) d).cert := by
  dsimp only
  rw [← projected_install s w reps D count B, ← projected_core s w reps D count B]
  exact reduction_frameFields s.base (projectedData s w.val) reps (reductionSeed s w D count)
    (reductionSeed_count s w D count) B

private theorem installed_scalar_fields (s : RowActuators.Layout n) (w : Tensor (ShapeCandidate.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C e m) :
    (CertificateScalars.installData s w D).cert.periodMax = CertificateScalars.value s w .periodMax ∧
    (CertificateScalars.installData s w D).cert.twist =
      CertificateScalars.decodeTwist (CertificateScalars.value s w .twist) := by
  simp only [CertificateScalars.installData, CertificateScalars.withScalars, eq_self, and_self]

set_option maxHeartbeats 500000 in
private theorem scalar_fields_shared (s : Layout n width c e m) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let d := decodedData s w reps D count B
    let a := (CertificateScalars.installData (shape s) (rawShape s w.val) d).cert
    d.cert.periodMax = a.periodMax ∧ d.cert.twist = a.twist := by
  intro d a
  let u := (instanceWitness s w).val
  let v := ReductionScalars.baseShape s.base (InstanceData.Reduction.root s u)
  let numbers : CoerciveNumbers := ⟨0, 0, 0, 0⟩
  have same : v = rawShape s w.val := root_aligned s w
  have check : CertificateScalars.value (shape s) v .twist = 1 ∨
      CertificateScalars.value (shape s) v .twist = 2 := by
    rw [same, ← scalar_aligned s w]
    exact CertificateScalars.twist_value (shape s) (scalarWitness s w)
  let decoded := InstanceData.Reduction.decodedData s u reps (CertificateScalars.ambientData (shape s) v D) count B
  have cap : CertificateScalars.value (shape s) v .periodMax = decoded.cert.periodMax :=
    columns s reps D count numbers B u check .periodMax
  have twist : CertificateScalars.value (shape s) v .twist = (decoded.cert.twist : ℝ) :=
    columns s reps D count numbers B u check .twist
  have decodeTwist := CertificateScalars.decodeTwist_cast check
  have installed := installed_scalar_fields (shape s) (rawShape s w.val) d
  dsimp only [decoded] at cap twist
  rw [same] at cap twist decodeTwist
  refine ⟨cap.symm.trans installed.1.symm, ?_⟩
  rw [show a.twist = _ from installed.2]
  exact Nat.cast_inj.mp (twist.symm.trans decodeTwist.symm)

/-- The period ceiling, parameter scales, twist and frame all refer to the
same data as the instance and nontriviality checks. -/
theorem domainFrame (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) (mode : Bridge.IsModeClass (decodedData s w reps D count B).cert.symmetries
      ProfileKey.azimuthOrder) : CertificateScalars.DomainFrame (decodedData s w reps D count B).cert := by
  let d := decodedData s w reps D count B
  let v := scalarWitness s w
  let raw := rawShape s w.val
  let a := (CertificateScalars.installData (shape s) raw d).cert
  have checked := CertificateScalars.installedDomainFrame (shape s) v d mode
  rw [scalar_aligned s w] at checked
  have period : d.cert.period = a.period := period_shared s w reps D count B
  have scalars := scalar_fields_shared s w reps D count B
  exact frame_transfer (a := a) (b := d.cert) checked (shared_frameFields s w reps D count B)
    period scalars.1 scalars.2 (installed_symmetries (shape s) raw d).symm

end
end AlpogeBuckmaster.Translation.InstanceScalars
