import Certificate.WeightEnclosureReduction
import Translation.InstanceDataReductionWeights
import Translation.WeightEnclosureContinuum

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData
open private pull_mem from Translation.AppendBlock
open private root_premise from Translation.InstanceDataReduction
open private speedWitness from Translation.InstanceDataWeightTables
noncomputable section

attribute [local irreducible] Region.Mem

private def defaultTests : Tuple Tensor [Vec 3,Flags 2] :=
  .cons (fun _ => 0) (.cons (fun _ => 0) .nil)

theorem weightInput_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s)) :
    (weightInput s).eval (.cons w .nil) = .cons (Reduction.weightData s w) .nil := by
  have one {P : TensorTy} (a : Tuple Tensor [P]) : a = .cons (a.get .here) .nil := by
    cases a with | cons w tail => cases tail; rfl
  unfold weightInput
  rw [TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval]
  rw [one ((ReductionView.modelLinkInput s.base s.model width).eval (.cons w .nil))]
  change (InstanceData.weightInput (Reduction.rowLayout s) width).eval
    ((ModelLink.instanceInput (Reduction.modelLayout s) width).eval (.cons (Reduction.modelView s w) .nil)) = _
  rw [one ((ModelLink.instanceInput (Reduction.modelLayout s) width).eval (.cons (Reduction.modelView s w) .nil))]
  exact one _

private theorem baseArgs_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (xs : Tuple Tensor (Reduction.Tests s)) (tail : Tuple Tensor [Vec 3,Flags 2]) :
    (baseArgs s).eval (.cons w (xs.append tail)) = .cons w xs := by
  cases xs with | cons ε xs =>
  cases xs with | cons r xs =>
  cases xs with | cons z xs =>
  cases xs with | cons v xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  cases tail with | cons d tail =>
  cases tail with | cons i tail =>
  cases tail
  rfl

def baseWitness (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (w : (certificate s p reps).witness) : (Reduction.certificate s).witness := by
  refine ⟨w.val,?_⟩
  intro xs hp
  have replay := baseArgs_eval s w.val xs defaultTests
  have h := w.property (xs.append defaultTests) ((pull_mem _ _ _ _ _ _ replay).2 hp)
  simp only [certificate,Region.inter_mem] at h
  exact (pull_mem _ _ _ _ _ _ replay).1 h.1

def enclosureWitness (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (w : (certificate s p reps).witness) : (enclosureCertificate s.weights.weights s.weights.bounds p).witness := by
  refine ⟨w.val,?_⟩
  intro xs hx
  cases xs with | cons ε xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons d xs =>
  cases xs with | cons i xs =>
  cases xs
  let base : Tuple Tensor (Reduction.Tests s) :=
    .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons q (.cons σ (.cons y (.cons (fun _ => 0) .nil)))))))
  let tail : Tuple Tensor [Vec 3,Flags 2] := .cons d (.cons i .nil)
  unfold Region.Mem at hx
  have pre := root_premise s w.val base hx.1
  have test := w.property (base.append tail) ((pull_mem _ _ _ _ _ _ (baseArgs_eval s w.val base tail)).2 pre)
  simp only [certificate,Region.inter_mem] at test
  have ev : (enclosureArgs s).eval (.cons w.val (base.append tail)) =
      .cons w.val (.cons ε (.cons q (.cons σ (.cons y (.cons d (.cons i .nil)))))) := rfl
  exact (pull_mem _ _ _ _ _ _ ev).1 test.2.1

private def weightWitness (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) :
    (InstanceData.weightTableCertificate s.weights).witness :=
  let mw := Reduction.modelWitness s w
  let fw := InstanceData.ModelLink.instanceWitness (Reduction.modelLayout s) s.weights s.forms
    (Reduction.modes s) (Reduction.modelPins s) mw
  let cw := InstanceData.fullCoupledWitness (Reduction.rowLayout s) s.weights s.forms (Reduction.modes s)
    (Reduction.modelPins s) fw
  InstanceData.coupledWeightWitness (Reduction.rowLayout s) s.weights (Reduction.modes s)
    (Reduction.modelPins s) cw

def flipWitness (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m)
    (w : (certificate s p reps).witness) : (flipCertificate s.weights.bounds s.weights.flips).witness :=
  speedWitness s.weights (weightWitness s (baseWitness s p w))

theorem flipWitness_data (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (w : (certificate s p reps).witness) :
    (flipWitness s p w).val = Reduction.weightData s w.val := rfl

private theorem catalogCheck_valid (s : Reduction.Layout n width c e m) (reps : Finset Label)
    (w : Tensor (Reduction.Data s)) (x : Tuple Tensor (Tests s))
    (h : (catalogCheck s reps).Mem w x) : s.weights.bounds.labels = harmonicCatalog s reps := by
  unfold Region.Mem catalogCheck at h
  have row := h.1 (fun j => Fin.elim0 j)
  change 0 < ((if s.weights.bounds.labels = harmonicCatalog s reps then 1 else 0 : ℤ) : ℝ) at row
  by_contra fail
  simp only [ite_eq_right fail, Int.cast_zero, lt_self_iff_false] at row

theorem harmonicCatalog_checked (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (w : (certificate s p reps).witness) :
    s.weights.bounds.labels = harmonicCatalog s reps := by
  let base : Tuple Tensor (Reduction.Tests s) :=
    .cons (fun _ => 1) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
      (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have pre := root_premise s w.val base (fun _ => zero_lt_one)
  have test := w.property (base.append defaultTests)
    ((pull_mem _ _ _ _ _ _ (baseArgs_eval s w.val base defaultTests)).2 pre)
  simp only [certificate,Region.inter_mem] at test
  exact catalogCheck_valid s reps w.val (base.append defaultTests) test.2.2

theorem harmonicCatalog_eq (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (q : Fin (Parameters s) → ℝ) :
    ((Reduction.decodedData s w reps D count B).bounds q).harmonics = harmonicCatalog s reps := by
  rw [Reduction.harmonics_eq]
  unfold harmonicCatalog ShapeValues.harmonics ShapeValues.referenceHarmonics
  let row := Reduction.rowLayout s
  let t := row.rowShift.shift
  let cell := ReferenceInstantiation.cellData s.base.base.base (ReductionView.referenceData s.base s.model w)
  let shape := ShapeCandidate.shapeData row cell
  let data := ShiftEnclosure.referenceData t (ShapeValues.shiftData t shape)
  let field := (ProfileField.givenJets (ShiftEnclosure.refC t) t.refMembers data).model
  have harmonic : GivenShape.harmonicsOf ProfileKey.azimuthOrder field =
      (fieldModes t.refMembers).image (labelHarmonic ProfileKey.azimuthOrder) := by
    rw [← fieldModes_eq (ShiftEnclosure.refC t) t.refMembers data]
    simp only [GivenShape.harmonicsOf,GivenShape.labelsOf,Finset.image_image]; rfl
  rw [harmonic]; rfl

theorem weightBoundsRetained (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) :
    let d := Reduction.decodedData s w.val reps D count B
    let X := Reduction.paperInstance s w.val
    withWeightBounds s.weights.weights s.weights.bounds (Reduction.weightData s w.val) d X.epsFrame X.muFrame = d :=
  Reduction.withWeightBounds_eq s (baseWitness s p w) reps D count B
    ((harmonicCatalog_checked s p w).trans (harmonicCatalog_eq s w.val reps D count B 0).symm)

/-- The checked bounds and the common piece tables survive installation into
the cumulative reduction record. -/
theorem boxUniform_boundValues (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) :
    let d := Reduction.decodedData s w.val reps D count B
    IsBoxUniform d ∧ ∃ F : GivenShape.BoundValuesEntry d, GivenShape.IsBoundValuesEntry d F := by
  let d := Reduction.decodedData s w.val reps D count B
  let X := Reduction.paperInstance s w.val
  let raw := Reduction.weightData s w.val
  let d' := withWeightBounds s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame
  have aligned : d' = d := weightBoundsRetained s p reps w D count B
  have checked : IsBoxUniform d' ∧ ∃ F : GivenShape.BoundValuesEntry d', GivenShape.IsBoundValuesEntry d' F :=
    ⟨boxUniform s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame,
      decodeBoundsEntry s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame,
      boundValuesEntry_valid s.weights.weights s.weights.bounds raw d X.epsFrame X.muFrame⟩
  rwa [aligned] at checked

theorem enclosure_of_reduction (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (Parameters s))
    (read : PresentsEnclosure p w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N)) :
    let d := Reduction.decodedData s w.val reps D count B
    let q := ReductionAdjoint.numbers s.base (Reduction.root s w.val) N
    ∀ v ∈ d.cert.params, InstanceSplit.EnclosureAdmissibleClauses (d.pieces v) (d.cert.period v)
      (d.bounds v) d.given d.givenHess q.epsSup q.epsGradSup q.ratio := by
  let d := Reduction.decodedData s w.val reps D count B
  let X := Reduction.paperInstance s w.val
  let q := ReductionAdjoint.numbers s.base (Reduction.root s w.val) N
  let d' := withWeightBounds s.weights.weights s.weights.bounds (Reduction.weightData s w.val)
    d X.epsFrame X.muFrame
  have eq : d' = d := weightBoundsRetained s p reps w D count B
  have reads : PresentsEnclosure p (enclosureWitness s p w).val d' q := eq.symm ▸ read
  have checked : ∀ v ∈ d'.cert.params, InstanceSplit.EnclosureAdmissibleClauses (d'.pieces v)
      (d'.cert.period v) (d'.bounds v) d'.given d'.givenHess q.epsSup q.epsGradSup q.ratio :=
    enclosure_admissible s.weights.weights s.weights.bounds p (enclosureWitness s p w)
      (Reduction.weightData s w.val) d q X.epsFrame X.muFrame reads
  rwa [eq] at checked

/-- Attach the continuum fields to the same decoded record as the reduction
and instance checks. The canonical weight installation is idempotent once
the static harmonic dictionary matches the reference decoder. -/
theorem continuum_of_reduction (s : Reduction.Layout n width c e m)
    (p : EnclosurePrograms (Reduction.Data s) (Parameters s) e m) (reps : Finset Label)
    (w : (certificate s p reps).witness) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (N : CoerciveNumbers) (B : ReductionEntries (Parameters s))
    (read : PresentsEnclosure p w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N))
    (coefficient : ∃ E : CoefficientEntry (Fin c) e m,
      CoefficientConditions (Reduction.decodedData s w.val reps D count B) E) :
    ContinuumConditionsGiven (Reduction.decodedData s w.val reps D count B) (Reduction.instanceData s w.val) := by
  let d := Reduction.decodedData s w.val reps D count B
  let X := Reduction.paperInstance s w.val
  let q := ReductionAdjoint.numbers s.base (Reduction.root s w.val) N
  let flip := flipWitness s p w
  let d' := withWeightBounds s.weights.weights s.weights.bounds flip.val d X.epsFrame X.muFrame
  have align : d' = d := by
    change withWeightBounds s.weights.weights s.weights.bounds (flipWitness s p w).val
      d X.epsFrame X.muFrame = d
    rw [flipWitness_data]
    exact weightBoundsRetained s p reps w D count B
  have hr : PresentsEnclosure p (enclosureWitness s p w).val d' q := align.symm ▸ read
  have hc : ∃ E : CoefficientEntry (Fin c) e m, CoefficientConditions d' E := align.symm ▸ coefficient
  have h : ContinuumConditionsGiven d' (Reduction.instanceData s w.val) :=
    continuum_of_checks s.weights.weights s.weights.bounds s.weights.flips flip p (enclosureWitness s p w)
      d (Reduction.instanceData s w.val) q X.epsFrame X.muFrame hr hc
  rwa [align] at h

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
