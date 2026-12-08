import Translation.InstanceDataReductionNativeRowsBase
import Translation.InstanceDataReductionNativeRowsBaseSchedule
import Translation.InstanceDataReductionNativeRowsConditions
import Translation.TreeRowNativeReplaySound

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell CellCalculus
open CellCalculusRecord (NativePivotBases)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
  (g : TreeGaugePhysical.NativeLayout v.tree v.keys)
  (faces : NativePivotBases P (rowLayout s).rowShift)
  (data : ∀ K b, TreeRowNative.ReasonReplayData v.rowPlan g K b)
local notation "layout₀" => a.cells.forReduction s a.reduction

local notation "idCell" => (.ret (.cons .here .nil) : TreeCandidate.Program.Values P P)
variable (w : (TreeRowNative.Plan.reasonCertificate idCell v.treeInput v.rowSources faces data).witness)
local notation "I" => v.inputs s a w.val
local notation "entries₀" => entries s a v.shells v.offset w.val
local notation "D₀" => replayData s a w.val v.reps entries₀
local notation "same" => cellMesh s a w.val v.reps entries₀
local notation "Q" => (layout₀).withCharges w.val D₀ same
local notation "R₀" => (layout₀).decodeWithPins w.val D₀ same

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges
set_option allowUnsafeReducibility true in
attribute [local irreducible] TreeRowConditions.DecodedReasons

private theorem InputLayout.accountedReasons_of_witness
    (gauge : (g.withDictionary v.treeInput).witness) (sameGauge : gauge.val = w.val)
    (row : (RowShift.certificate (rowLayout s).rowShift).witness)
    (rowValue : row.val = (layout₀).toLayout.rowData w.val)
    (cell : CellCalculusConditions Q R₀)
    (mesh : IsCellMesh (D₀).mesh)
    (basis : IncludedAt w.val ((layout₀).toLayout.pivotBasisCertificate faces).premise
      ((layout₀).toLayout.pivotBasisCertificate faces).conclusion) :
    TreeRowConditions.DecodedReasons (D := Q) (R := R₀)
      (v.treeLayout s a w.val) (v.treeTables s a w.val) (v.rowsLayout s a w.val) := by
  have replayed := TreeRowNative.Plan.accountedRows_of_witness (l := layout₀) (p := v.tree)
    (q := v.keys) (z := v.rowPlan) (g := g) v.treeInput v.rowSources faces data w D₀ same
    row rowValue cell mesh basis gauge sameGauge
  simpa only [InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes,
    InputLayout.rowsLayout, InputLayout.layerSource, InputLayout.sameMesh, InputLayout.keyValues,
    cellLayout, CellCalculusRecord.project, TreeCandidate.Program.read] using! replayed

/-- Replay the row reason and gauge tests after checking the cell layout. -/
theorem InputLayout.rowConditions_of_witness
    (base : (v.baseRowCertificate s a g).witness) (sameBase : base.val = w.val)
    (row : (RowShift.certificate (rowLayout s).rowShift).witness)
    (rowValue : row.val = (layout₀).toLayout.rowData w.val)
    (cell : CellCalculusConditions Q R₀)
    (mesh : IsCellMesh (D₀).mesh)
    (order : (I).D.azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder)
    (positive : (I).D.azimuthOrder ≠ 0)
    (basis : IncludedAt w.val ((layout₀).toLayout.pivotBasisCertificate faces).premise
      ((layout₀).toLayout.pivotBasisCertificate faces).conclusion) :
    RowConditionsGiven I := by
  let base₀ : (v.baseRowCertificate s a g).witness := ⟨w.val, sameBase ▸ base.property⟩
  let gauge := v.baseGaugePass s a g base₀
  have checked := v.baseRow_of_witness s a g base₀ order positive cell
  have reasons := v.accountedReasons_of_witness s a g faces data w gauge rfl row rowValue cell mesh basis
  refine v.rowConditions_of_checks s a w.val ?_ ?_ ?_ ?_
  · exact checked.1
  · exact cell
  · exact reasons
  · exact checked.2

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
