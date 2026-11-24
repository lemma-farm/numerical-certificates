import Translation.CellReductionPivotMetadata
import Translation.AssemblyRowFunctionalNativeStack

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates ComplexNode
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellFormula
open TreeCandidate.Program
open CellReductionPivot (RowMaps metadata)
open private rowMap rowMap_eval nativeDatumDecidable CMap.eval from Translation.CellReductionPivotRows
open private rowMap_metadata from Translation.CellReductionPivotMetadata
noncomputable section

/-- Compile the exact relation evaluator on any finite set of relation and datum addresses. -/
def relationMatrix {L : CellLayout} {r c : ℕ} (a : RowMaps P L)
    (rel : Fin r → L.RelIndex) (datum : Fin c → L.Datum) : Values P (CMat r c) :=
  AssemblyRows.RowMapProgram.stack fun i j => @rowMap P L (nativeDatumDecidable L) a (datum j) (rel i)

theorem relationMatrix_metadata {L : CellLayout} {r c : ℕ} (a : RowMaps P L)
    (rel : Fin r → L.RelIndex) (datum : Fin c → L.Datum) :
    relationMatrix a rel datum = relationMatrix a.metadata rel datum := by
  unfold relationMatrix
  congr 1
  funext i j
  exact rowMap_metadata a (rel i) (datum j)

theorem relationMatrix_at {L : CellLayout} {r c : ℕ} (a : RowMaps P L)
    (rel : Fin r → L.RelIndex) (datum : Fin c → L.Datum)
    (v : Tensor P) (b : TreeRelationRows.Input L) (h : a.Matches b v)
    (box : IsCellBox L.box) (face : ∀ s, IsFaceSegment (L.segment s)) (checked : b.Matches)
    (i : Fin r) (j : Fin c) :
    read (relationMatrix a rel datum) v (pairCoord i j) = L.relationRow (rel i) (datum j) := by
  rw [relationMatrix, AssemblyRows.RowMapProgram.stack_at]
  let _ : DecidableEq L.Datum := nativeDatumDecidable L
  change CMap.eval (@rowMap P L (nativeDatumDecidable L) a (datum j) (rel i)) v = _
  rw [rowMap_eval L a b v h, TreeRelationRows.finiteRelationRow_eq L b box face checked]

end
end AlpogeBuckmaster.Translation.TreeRowNative
