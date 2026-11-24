import Translation.CellCalculusRecordParams
import Translation.TreeRelationRows

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates
open ComplexNode (CMat)
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
noncomputable section

/-- Read the selected block from the finite moment formulas in the same row
and solved-datum order as the native parameter plan. -/
def finitePivotBlock {L : CellLayout} (p : CellParam.Selection L rows)
    (t : TreeRelationRows.Input L) : Tensor (CMat rows rows) :=
  fun o => TreeRelationRows.finiteRelationRow L t (p.selection (o 0)) (p.solved (o 1))

theorem finitePivotBlock_eq {L : CellLayout} (p : CellParam.Selection L rows)
    (t : TreeRelationRows.Input L) (hK : IsCellBox L.box)
    (hS : ∀ s, IsFaceSegment (L.segment s)) (h : t.Matches) :
    finitePivotBlock p t = p.blockTensor := by
  unfold finitePivotBlock CellParam.Selection.blockTensor
  rw [TreeRelationRows.finiteRelationRow_eq _ _ hK hS h]
  rfl

/-- The installed plan uses the exact same row and solved-column ordering in
its finite matrix as the inverse check uses. -/
theorem Layout.finitePivotBlock_eq {s : RowShift.Layout n} (l : Layout P s k) (w : Tensor P)
    (K : Fin n) (ι : (s.mesh.cells K).resolved)
    (t : TreeRelationRows.Input (CellCalculusLayout.layout s (l.rowData w) K ι))
    (hK : IsCellBox ((l.mesh w).box K)) (h : t.Matches) :
    finitePivotBlock ((l.plan w).selection K ι) t =
      ((l.plan w).selection K ι).blockTensor := by
  apply CellCalculusRecord.finitePivotBlock_eq _ _ hK _ h
  intro j
  exact CellCalculusLayout.face_valid hK CellCalculusLayout.intervalCoef_leading
    (CellCalculusLayout.sideTag (s.mesh.cells K).axis j)

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
