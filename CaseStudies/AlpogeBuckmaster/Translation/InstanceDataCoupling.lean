import Certificate.InstanceDataCoupling
import Translation.InstanceDataGiven
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates ComplexNode
open RowActuators (Layout)
open ShapeCandidate (Data Tests)
open private pull from Certificate.AppendBlock
open private baseArgs_eval pull_mem from Translation.AppendBlock
open private weightArgs_eval from Translation.CellConstants
noncomputable section

abbrev coupledCell (s : Layout n) (w : Tensor (CoupledData s width)) : Tensor (Data s) :=
  AppendBlock.baseData width w

def coupledWeights (s : Layout n) (w : Tensor (CoupledData s width)) : Tensor (CVec width) :=
  ((weightInput s width).eval (.cons w .nil)).get .here

private theorem one {t : TensorTy} (xs : Tuple Tensor [t]) :
    xs = .cons (xs.get .here) .nil := by
  cases xs with | cons v rest => cases rest; rfl

private theorem weightsArgs_eval (s : Layout n) (w : Tensor (CoupledData s width))
    (ε : Tensor R0) r z v q σ y h :
    (weightArgs s width).eval
      (.cons w (.cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil))))))))) =
      .cons (coupledWeights s w) (.cons ε .nil) := by
  rw [weightArgs,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  change ((weightInput s width).eval (.cons w .nil)).append (.cons ε .nil) = _
  rw [one ((weightInput s width).eval _)]
  rfl

private def tests (s : Layout n) (ε : Tensor R0) : Tuple Tensor (Tests s) :=
  .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))

attribute [local irreducible] Region.Mem

variable (s : Layout n) (t : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM)
  (m : ModeLayout s.rowShift.shift.chart.parameters nE nM)
  (pins : InstanceDataPins.Layout (Data s) s.rowShift.shift.chart.parameters n)

private theorem positive_test (w : Tensor (CoupledData s width)) (ε : Tensor R0) (he : ∀ u, 0 < ε u) :
    (coupledCertificate s t m pins).premise.Mem w (tests s ε) := by
  let r := (certificate s m).premise
  have h : r.Mem (coupledCell s w) (tests s ε) := by
    change (CellConstants.certificate s).premise.Mem _ _
    unfold CellConstants.certificate ShapeCandidate.certificate Region.Mem
    change (∀ u, 0 < ε u) ∧ True
    exact ⟨he,trivial⟩
  exact (pull_mem _ r _ _ _ _ (baseArgs_eval (a := (Data s).shape.head!) (b := width) w (tests s ε))).mpr h

def coupledCellWitness (w : (coupledCertificate s t m pins).witness) : (certificate s m).witness :=
  ⟨coupledCell s w.val, fun xs h => by
    have args := baseArgs_eval (a := (Data s).shape.head!) (b := width) w.val xs
    have pass := w.property xs ((pull_mem _ _ _ _ _ _ args).mpr h)
    simp only [coupledCertificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ args).mp pass.1⟩

def coupledPinWitness (w : (coupledCertificate s t m pins).witness) :
    (InstanceDataPins.certificate pins).witness := by
  refine ⟨coupledCell s w.val,?_⟩
  intro xs h
  cases xs with | cons ε tail =>
    cases tail
    have he : ∀ u, 0 < ε u := by unfold Region.Mem at h; exact h.1
    have pass := w.property _ (positive_test s t m pins w.val ε he)
    simp only [coupledCertificate,Region.inter_mem] at pass
    have args : (((AppendBlock.baseArgs (Data s).shape.head! width (Tests s)).pipeMaps
        (modeArgs s)).eval (.cons w.val (tests s ε))) =
        .cons (coupledCell s w.val) (.cons ε .nil) := by
      have eq := TensorMap.pipeMaps_eval
        (AppendBlock.baseArgs (Data s).shape.head! width (Tests s)) (modeArgs s)
        (.cons w.val (tests s ε))
      exact eq.trans (congrArg (modeArgs s).eval
        (baseArgs_eval (a := (Data s).shape.head!) (b := width) w.val (tests s ε)))
    exact (pull_mem _ _ _ _ _ _ args).mp pass.2.1

def coupledWeightWitness (w : (coupledCertificate s t m pins).witness) :
    (weightTableCertificate t).witness := by
  refine ⟨coupledWeights s w.val,?_⟩
  intro xs h
  cases xs with | cons ε tail =>
    cases tail
    have he : ∀ u, 0 < ε u := by unfold Region.Mem at h; exact h.1
    have pass := w.property _ (positive_test s t m pins w.val ε he)
    simp only [coupledCertificate,Region.inter_mem] at pass
    exact (pull_mem _ _ _ _ _ _ (weightsArgs_eval s w.val ε _ _ _ _ _ _ _)).mp pass.2.2.1

private theorem modeCoercivityArgs_eval (w : Tensor (CoupledData s width)) (ε : Tensor R0) :
    let shift := RowActuators.shiftTable s (ShapeCandidate.baseData s (coupledCell s w))
    (modeCoercivityArgs s width).eval (.cons w (tests s ε)) =
      .cons (ShiftEnclosure.scalarData s.rowShift.shift shift) (.cons ε (.cons (coupledWeights s w) (.cons ε .nil))) := by
  intro shift
  let inputs := tests s ε
  let project := AppendBlock.baseArgs (Data s).shape.head! width (Tests s)
  have bp := baseArgs_eval (a := (Data s).shape.head!) (b := width) w inputs
  have cell := (TensorMap.pipeMaps_eval project (CellConstants.weightArgs s) (.cons w inputs)).trans
    (congrArg (CellConstants.weightArgs s).eval bp)
  have hcell := cell.trans (weightArgs_eval s (coupledCell s w) ε
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0))
  have wt := weightsArgs_eval s w ε (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)
  exact (TensorMap.pairMaps_eval (project.pipeMaps (CellConstants.weightArgs s)) (weightArgs s width)
    (.cons w inputs)).trans (congrArg₂ Tuple.append hcell wt)

/-- The mode coercivity used by the shift inequalities is the same number
used by the decoded weights. -/
theorem coupled_cMu (w : (coupledCertificate s t m pins).witness) :
    (coupledWeights s w.val (vecCoord t.weights.cMu)).re =
      ShiftEnclosure.packedEntry
        (RowActuators.shiftTable s (ShapeCandidate.baseData s (coupledCell s w.val))) 0
        ScalarField.cMu.column := by
  let shift := RowActuators.shiftTable s (ShapeCandidate.baseData s (coupledCell s w.val))
  let a := ShiftEnclosure.packedEntry shift 0 ScalarField.cMu.column
  let b := (coupledWeights s w.val (vecCoord t.weights.cMu)).re
  change b = a
  by_contra ne
  let ε := |a-b|
  let e : Tensor R0 := fun _ => ε
  have he : 0 < ε := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have pass := w.property _ (positive_test s t m pins w.val e (fun _ => he))
  simp only [coupledCertificate,Region.inter_mem] at pass
  let rows := ShiftEnclosure.scalarData s.rowShift.shift shift
  have args := modeCoercivityArgs_eval s w.val e
  have h := pass.2.2.2
  unfold Region.Mem modeCoercivityCheck at h
  rw [TensorMap.pipeMaps_eval,args] at h
  let env : Tuple Tensor [ScalarWitness,R0,CVec width,R0] :=
    .cons rows (.cons e (.cons (coupledWeights s w.val) (.cons e .nil)))
  let u := (readField (.here : Slot [ScalarWitness,R0,CVec width,R0] _) .cMu).eval env
  let v := (CellRows.endpoint (.next (.next .here) : Slot [ScalarWitness,R0,CVec width,R0] _) t.weights.cMu).eval env
  have hu (i : Coord []) : u i = a :=
    (readField_eval _ _ .cMu i).trans (ShiftEnclosure.scalarData_value s.rowShift.shift shift .cMu)
  have hv (i : Coord []) : v i = b := CellRows.endpoint_eval _ _ _ _
  have p := h.1 (fun i => Fin.elim0 i)
  change 0 < ∑ i : Coord [], ∑ j : Coord [], ∑ _ : Coord [], (ε-Real.sqrt ((u i-v j)^2)) at p
  simp [Coord, hu, hv, Real.sqrt_sq_eq_abs, ε] at p

end
end AlpogeBuckmaster.Translation.InstanceData
