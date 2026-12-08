import Translation.CellCalculusLayout
import Translation.CellParam

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open NumericalCertificates
open Breakdown.CertCell CellCalculus Breakdown.CellCert.CellFormula
open ComplexNode (CMat)
noncomputable section

/-- Only resolved labels need selection data. Unresolved labels have empty
relation and skeleton tables in the paper's total layout function. -/
structure ParamPlan (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) where
  rows (i : Fin n) : (mesh s w).resolved i → ℕ
  selection (i : Fin n) (ι : (mesh s w).resolved i) : CellParam.Selection (layout s w i ι) (rows i ι)

private def noSelection (L : CellLayout) : CellParam.Selection L 0 where
  selection := Fin.elim0
  solved := ⟨Fin.elim0,fun i => i.elim0⟩
  skeleton := ∅

private def paramTable (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) (plan : ParamPlan s w)
    (i : Fin n) (ι : ℤ × ℤ) :
    (P : ParamData (layout s w i ι).Datum) × (Fin P.relCount → (layout s w i ι).RelIndex) :=
  if h : ι ∈ (mesh s w).resolved i then
    let sel := plan.selection i ⟨ι,h⟩
    ⟨sel.decode,sel.selection⟩
  else
    let sel := noSelection (layout s w i ι)
    ⟨sel.decode,sel.selection⟩

def modeLayouts (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) (plan : ParamPlan s w)
    (i : Fin n) : CellModeLayouts :=
  { bases := cellBases ((mesh s w).box i), layout := layout s w i,
    param := fun ι => (paramTable s w plan i ι).1,
    selection := fun ι => (paramTable s w plan i ι).2 }

/-- The checked matrices are the solved blocks of the actual decoded layouts,
with inverse candidates read by finite programs on the same parent tensor. -/
structure ParamReplay (s : RowShift.Layout n) (rowData : Tensor (RowShift.Data s))
    (plan : ParamPlan s rowData) (parent : Tensor W) where
  inv (i : Fin n) (ι : (mesh s rowData).resolved i) : Tensor (CMat (plan.rows i ι) (plan.rows i ι))
  check (i : Fin n) (ι : (mesh s rowData).resolved i) :
    ModeCover.Replay parent (shapes := [[],[plan.rows i ι]])
      (CellParam.inverseCheck _ (decide (plan.selection i ι).Valid))
      (fun _ : Unit => CellParam.inverseArgs (plan.selection i ι) (inv i ι))

private theorem modeLayouts_param_valid (s : RowShift.Layout n) (w : Tensor (RowShift.Data s))
    (plan : ParamPlan s w) (parent : Tensor W) (checks : ParamReplay s w plan parent)
    (i : Fin n) (ι : ℤ × ℤ) (h : ι ∈ (mesh s w).resolved i) :
    IsCellParam ((modeLayouts s w plan i).layout ι)
      ((modeLayouts s w plan i).param ι) ((modeLayouts s w plan i).selection ι) := by
  have pass := (plan.selection i ⟨ι,h⟩).isCellParam_of_replay parent _ (checks.check i ⟨ι,h⟩)
  let sel := plan.selection i ⟨ι,h⟩
  have ht : paramTable s w plan i ι = ⟨sel.decode,sel.selection⟩ := by
    unfold paramTable
    exact dite_eq_left h
  change IsCellParam (layout s w i ι) (paramTable s w plan i ι).1 (paramTable s w plan i ι).2
  rw [ht]
  exact pass

structure Conditions (s : RowShift.Layout n) (w : Tensor (RowShift.Data s)) (plan : ParamPlan s w) :
    Prop where
  axis_modes : ∀ i, ((mesh s w).box i).IsAxis → ∀ ι ∈ (mesh s w).resolved i, ι.1 = 0
  layouts_valid : ∀ i, IsCellModeLayouts s.rows.azimuthOrder (mesh s w) i (modeLayouts s w plan i)
  pressure_placed : ∀ i, ∀ ι ∈ (mesh s w).resolved i, IsPressureSegmentation ((modeLayouts s w plan i).layout ι) ∧
    ∀ j, (((modeLayouts s w plan i).layout ι).presSegment j).radial →
      (((modeLayouts s w plan i).layout ι).presSegment j).level ≠ 0
  gauge_placed : ∀ i, ∀ ι ∈ (mesh s w).resolved i, ((modeLayouts s w plan i).layout ι).gauge.radial →
    ((modeLayouts s w plan i).layout ι).gauge.level ≠ 0 ∧
      0 ≤ min ((modeLayouts s w plan i).layout ι).gauge.level ((modeLayouts s w plan i).layout ι).gauge.other
  plane_matched : ∀ i, ∀ ι ∈ (mesh s w).resolved i, labelFlip ι ∈ (mesh s w).resolved i →
    IsPlaneMatched ((modeLayouts s w plan i).layout ι) ((modeLayouts s w plan i).layout (labelFlip ι))

/-- Combine the canonical geometry and the checked relation pivots for
all resolved cell modes. -/
theorem conditions_of_replay (s : RowShift.Layout n) (w : Tensor (RowShift.Data s))
    (plan : ParamPlan s w) (geometry : Geometry s w)
    (parent : Tensor W) (checks : ParamReplay s w plan parent) :
    Conditions s w plan where
  axis_modes := geometry.axis_modes
  layouts_valid i :=
    ⟨geometry.positive i, geometry.harmonic i, fun _ _ => rfl, geometry.skeletonDeg i,
      modeLayouts_param_valid s w plan parent checks i⟩
  pressure_placed i ι _ := geometry.pressure_placed i ι
  gauge_placed i ι _ := geometry.gauge_placed i ι
  plane_matched i ι _ _ := geometry.plane_matched i ι (labelFlip ι)


theorem conditions_of_witness (s : RowShift.Layout n) (w : (certificate s).witness)
    (plan : ParamPlan s w.val) (checks : ParamReplay s w.val plan w.val) :
    Conditions s w.val plan :=
  conditions_of_replay s w.val plan (geometry_of_witness s w) w.val checks

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
