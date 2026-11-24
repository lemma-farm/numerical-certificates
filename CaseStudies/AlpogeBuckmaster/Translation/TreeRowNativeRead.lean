import Translation.TreeRowNativeAddress
import Translation.TreeRowNativeResidual

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus Assembly
open TreeCandidate.Program
open CellCalculusRecord (FiniteLayout)
noncomputable section

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable (l : FiniteLayout Q shift k) (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh)

set_option maxHeartbeats 500000 in
/-- A packed row comparison tests the actual paper row vector of the decoded tree. -/
theorem packedRow_paper {P : TensorTy} (p : TreeCandidate.Static.Plan l)
    (tree : Values P p.Data) (v : Tensor P) (keys : p.KeyValues)
    (rows : TreeRowConditions.RowLayout (p.realize w D same keys)
      (TreeCandidate.Packed.tables (p.realize w D same keys) (p.codes w D same keys) (read tree v)))
    (K : Fin D.mesh.count) (b : PaperVar l w D same K) (j : Fin p.slaved) :
    read (packedRow p tree (nativeCell l w D same K) (datumEquiv l w D same K b)) v
      (pairCoord (0 : Fin 1) j) =
      (TreeRowConditions.decodeRows _ _ rows).rowVec K b j := by
  rw [packedRow_at, ← datum_embedding l w D same K b]
  unfold RowEntry.rowVec
  exact (ite_eq_left (Finset.mem_univ j)).symm


end
end AlpogeBuckmaster.Translation.TreeRowNative
