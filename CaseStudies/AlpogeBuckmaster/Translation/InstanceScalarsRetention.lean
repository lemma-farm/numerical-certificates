import Translation.InstanceScalarsAnalytic

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open private root_aligned from Translation.InstanceScalarsNontrivial
noncomputable section

private structure OverlayFields (t : ShiftEnclosure.Layout) (table : Tensor (ShiftEnclosure.Data t))
    (freq : Tensor (ShapeValues.Data t)) (d : ExtendedCertificateData t.chart.parameters) : Prop where
  weightMax : d.weightMax = ShiftEnclosure.packedEntry table 0 ScalarField.weightMax.column
  multiplierWeight : d.multiplierWeight = ShiftEnclosure.packedEntry table 0 ScalarField.multiplierWeight.column
  coerciveTotal : d.coerciveTotal = ShiftEnclosure.packedEntry table 0 ScalarField.coerciveTotal.column
  actuatorBound : d.actuatorBound = ShiftEnclosure.packedEntry table 0 ScalarField.actuatorBound.column
  modelFormBound : d.modelFormBound = ShiftEnclosure.packedEntry table 0 ScalarField.modelFormBound.column
  formBound : d.formBound = ShiftEnclosure.packedEntry table 0 ScalarField.formBound.column
  sizeBound : d.sizeBound = ShiftEnclosure.packedEntry table 0 ScalarField.sizeBound.column
  supBound : d.supBound = ShiftEnclosure.packedEntry table 0 ScalarField.supBound.column
  twist : d.twist = CertificateScalars.decodeTwist (ShiftEnclosure.packedEntry table 0 ScalarField.twist.column)
  periodMax : d.periodMax = ShiftEnclosure.packedEntry table 0 ScalarField.periodMax.column
  defectMax : d.defectMax = ShiftEnclosure.packedEntry table 0 ScalarField.defectMax.column
  stiffOffset : d.stiffOffset = ShiftEnclosure.packedEntry table 0 ScalarField.stiffOffset.column
  adjointSet : d.adjointSet = ShiftEnclosure.adjoints t
  radius : d.radius = fun i => ShiftEnclosure.packedEntry table (ShiftEnclosure.offRadius t) i.val
  scale : d.scale = fun i => ShiftEnclosure.packedEntry table (ShiftEnclosure.offScale t) i.val
  stiffRadius : d.stiffRadius = ShiftEnclosure.packedEntry table 0 ScalarField.stiffRadius.column
  stiffNorm : d.stiffNorm = ShiftEnclosure.packedEntry table 0 ScalarField.stiffNorm.column
  frame : d.frame = frameMatrix (Frame.decode (ShiftEnclosure.planes t table) 0)
  weight : d.weight = ShiftEnclosure.packedEntry table 0 ScalarField.weight.column
  weightFn : d.weightFn = fun _ => ShiftEnclosure.packedEntry table 0 ScalarField.weight.column
  rowBound : d.rowBound = ShiftEnclosure.packedEntry table 0 ScalarField.rowBound.column
  gapSize : d.gapSize = ShiftEnclosure.packedEntry table 0 ScalarField.gapSize.column
  formShift : d.formShift = ShiftEnclosure.packedEntry table 0 ScalarField.formShift.column
  coerciveL2 : d.coerciveL2 = ShiftEnclosure.packedEntry table 0 ScalarField.coerciveL2.column
  coercivePin : d.coercivePin = ShiftEnclosure.packedEntry table 0 ScalarField.coercivePin.column
  period : d.period = ShapeValues.periodAt t freq
  profile : d.profile = ShiftEnclosure.familyAt t table
  target : d.target = fun q i => pinValue (d.pin i)
    (fun σ y => fderiv ℝ (ShiftEnclosure.familyAt t table q σ) y)

private theorem install_eq (s : RowActuators.Layout n) (v : Tensor (ShapeCandidate.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C e m)
    (h : OverlayFields s.rowShift.shift (CertificateScalars.shiftTable s v) (ShapeCandidate.shapeData s v) D.cert)
    (coercivity : D.coercivity = CertificateScalars.value s v .coercivity)
    (pinWeight : D.pinWeight = CertificateScalars.value s v .pinWeight)
    (cMu : ∀ q, (D.pieces q).cμ = CertificateScalars.value s v .cMu) :
    CertificateScalars.installData s v D = D := by
  let cap := ShiftEnclosure.packedEntry (CertificateScalars.shiftTable s v) 0 ScalarField.cMu.column
  have pieces : (fun q => {D.pieces q with cμ := cap}) = D.pieces := by
    funext q
    have same : cap = (D.pieces q).cμ := (cMu q).symm
    rw [same]
  dsimp only [cap] at pieces
  unfold CertificateScalars.installData CertificateScalars.withScalars ShiftEnclosure.withParameters
  dsimp only [CertificateScalars.value] at coercivity pinWeight ⊢
  rw [← h.weightMax, ← h.multiplierWeight, ← h.coerciveTotal, ← h.actuatorBound, ← h.modelFormBound,
    ← h.formBound, ← h.sizeBound, ← h.supBound, ← h.twist, ← h.periodMax, ← h.defectMax, ← h.stiffOffset,
    ← h.adjointSet, ← h.radius, ← h.scale, ← h.stiffRadius, ← h.stiffNorm, ← h.frame, ← h.weightFn,
    ← h.rowBound, ← h.gapSize, ← h.formShift, ← h.coerciveL2, ← h.coercivePin, ← h.period,
    ← h.target, ← h.profile, ← h.weight, ← coercivity, ← pinWeight, pieces]

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

private theorem decodedScalarTable :
    CertificateScalars.shiftTable (shape s) (rawShape s w.val) =
      InstantiationCandidate.shiftTable s.base.base.base
        (ReductionCandidate.core s.base.base.base (ReductionAdjoint.reductionData s.base (rootWitness s w).val)) := by
  rw [← root_aligned s w]
  rfl

private theorem modelFormBound_shared :
    (decodedData s w reps D count B).cert.modelFormBound = CertificateScalars.value (shape s) (rawShape s w.val) .modelFormBound := by
  let a := ReductionAdjoint.baseData s.base (rootWitness s w).val
  change ShiftEnclosure.packedEntry (FrozenEnclosureCandidate.shiftTable s.base.base a) 0 _ =
    ShiftEnclosure.packedEntry (CertificateScalars.shiftTable (shape s) (rawShape s w.val)) 0 _
  rw [decodedScalarTable s w, FrozenEnclosureCandidate.shiftTable_eq]
  rfl

private theorem weightFn_shared :
    (decodedData s w reps D count B).cert.weightFn = fun _ => CertificateScalars.value (shape s) (rawShape s w.val) .weight := by
  let u := ReductionScalars.baseShape s.base (rootWitness s w).val
  change (fun _ => ShiftEnclosure.packedEntry (ShapeValues.shiftData (shape s).rowShift.shift
    (ShapeCandidate.shapeData (shape s) u)) 0 ScalarField.weight.column) = _
  have aligned : u = rawShape s w.val := root_aligned s w
  rw [aligned, ShapeCandidate.shift_eq]
  rfl

set_option maxHeartbeats 550000 in
private theorem overlayFields :
    OverlayFields (shape s).rowShift.shift (CertificateScalars.shiftTable (shape s) (rawShape s w.val))
      (ShapeCandidate.shapeData (shape s) (rawShape s w.val)) (decodedData s w reps D count B).cert := by
  let u := ReductionScalars.baseShape s.base (rootWitness s w).val
  have shift : CertificateScalars.shiftTable (shape s) (rawShape s w.val) =
      CertificateScalars.shiftTable (shape s) u := congrArg (CertificateScalars.shiftTable (shape s)) (root_aligned s w).symm
  refine ⟨rfl, rfl, rfl, rfl, modelFormBound_shared s w reps D count B, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_, weightFn_shared s w reps D count B, ?_, ?_, ?_, ?_, ?_,
    period_shared s w reps D count B, profile_shared s w reps D count B, ?_⟩
  all_goals (rw [shift]; rfl)

/-- Reinstalling the checked scalar and frame columns preserves the entire
paper layer, including the dependent row data and analytic fields. -/
theorem installData_eq :
    CertificateScalars.installData (shape s) (rawShape s w.val) (decodedData s w reps D count B) =
      decodedData s w reps D count B := by
  let x := decodedData s w reps D count B
  apply install_eq _ _ _ (overlayFields s w reps D count B)
  · change x.coercivity = CertificateScalars.value (shape s) (rawShape s w.val) .coercivity
    unfold CertificateScalars.value
    rw [decodedScalarTable s w]
    rfl
  · change x.pinWeight = CertificateScalars.value (shape s) (rawShape s w.val) .pinWeight
    unfold CertificateScalars.value
    rw [decodedScalarTable s w]
    rfl
  · intro q
    change (x.pieces q).cμ = CertificateScalars.value (shape s) (rawShape s w.val) .cMu
    unfold CertificateScalars.value
    rw [decodedScalarTable s w]
    rfl

theorem install_cert_eq :
    (CertificateScalars.installData (shape s) (rawShape s w.val) (decodedData s w reps D count B)).cert =
      (decodedData s w reps D count B).cert :=
  congrArg CellLayerData.cert (installData_eq s w reps D count B)

end
end
end AlpogeBuckmaster.Translation.InstanceScalars
