import Translation.AssemblyCellLayerResiduals
import Translation.AssemblyBlindness
import Translation.TreeCandidateGather

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyBlindness
open AssemblyCellBlocks
open TreeCandidate.Packed (fieldOffset complexMatrix)
open private fields cellTables from Translation.AssemblyCellBlockPack
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
private theorem cellTableRowMap (a : CellAxes) (c : AssemblyCellBlocks.Packed.Codes a)
    (start : ℕ) (u : Tensor (CVec n)) :
    (cellTables a c start u).rowMap =
      TreeCandidate.Program.read (complexMatrix (fieldOffset start (fields a) 2)) u := rfl

noncomputable section
variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
    (L : Axes D R)
    (block : TensorMap [P] [CVec (AssemblyCellBlocks.Packed.width L)])

def blockFieldOffset (K : Fin D.mesh.count) (i : ℕ) : ℕ :=
  fieldOffset (((List.finRange D.mesh.count).take K.val).map (fun h => (fields (L.cell h)).sum)).sum
    (fields (L.cell K)) i

/-- Project the rectangular row map from field 2 of the actual cell block. -/
def rowMapView (K : Fin D.mesh.count) : Values P (CMat (L.cell K).rows (L.cell K).vars) :=
  block.pipeMaps (complexMatrix (blockFieldOffset L K 2))

private theorem pairCoord_eta {m n : ℕ} (o : Coord [m,n]) : pairCoord (o 0) (o 1) = o := by
  funext j
  fin_cases j <;> rfl

theorem rowMapView_eval (c : ∀ K, AssemblyCellBlocks.Packed.Codes (L.cell K))
    (s : Seeds D R T) (w : Tensor P) (K : Fin D.mesh.count) :
    read (rowMapView L block K) w = rowMapTable
      (decodeEntries L (AssemblyCellBlocks.Packed.tables L c block w) s).assembly K (L.var K) := by
  funext o
  let i : Fin (L.cell K).rows := o 0
  let j : Fin (L.cell K).vars := o 1
  have eta : pairCoord i j = o := pairCoord_eta o
  rw [← eta, rowMapView, read_pipeMaps]
  change _ = (AssemblyCellBlocks.Packed.tables L c block w K).rowMap
    (pairCoord i (L.var K ((L.var K).symm j)))
  rw [(L.var K).apply_symm_apply j, AssemblyCellBlocks.Packed.tables, cellTableRowMap]
  rfl

def weightFactorView (rank : Fin D.mesh.count → ℕ)
    (f : Values P (CVec (AssemblyCellBlocks.Packed.weightFactorWidth L rank))) (K : Fin D.mesh.count) :
    Values P (CMat (rank K) (L.cell K).rows) :=
  f.pipeMaps (complexMatrix (∑ i ∈ Finset.Iio K, rank i * (L.cell i).rows))

theorem weightFactorView_eval (rank : Fin D.mesh.count → ℕ)
    (f : Values P (CVec (AssemblyCellBlocks.Packed.weightFactorWidth L rank))) (w : Tensor P)
    (s : Seeds D R T) (W : Tables L) (K : Fin D.mesh.count) :
    read (weightFactorView L rank f K) w = AssemblyCellBlocks.Packed.weightFactors L rank f w s W K := rfl

private def transpose (n : ℕ) : Values (CMat n n) (CMat n n) :=
  tensorMap [matrix] =>
    letTensor t : CMat n n := ∑ᵀ (i,j) over [matrix[j,i] as z] => z;
    yieldTensors [t]

private theorem transpose_eval (a : Tensor (CMat n n)) (i j : Fin n) :
    read (transpose n) a (pairCoord i j) = a (pairCoord j i) := by
  change (∑ u : Coord [n,n], a u * gateC j (u 0) * gateC i (u 1)) = _
  rw [sumMatrix]
  change (∑ x : Fin n, ∑ y : Fin n, a (pairCoord x y) * gateC j x * gateC i y) = _
  simp [gateC_eq, mul_ite]

/-- The two kept forms and the port form are already square coefficient
tables in native variable order. Gather their pressure rows or columns. -/
def pressureSliceView (K : Fin D.mesh.count)
    (p : Fin pressure → Fin (L.cell K).vars)
    (a : Values (CVec packed) (CMat (L.cell K).vars (L.cell K).vars))
    (view : Values P (CVec packed)) (right : Bool) : Values P (CMat pressure (L.cell K).vars) :=
  let g := if right then a.pipeMaps (transpose (L.cell K).vars) else a
  view.pipeMaps (TreeCandidate.Packed.gather g p id)

theorem pressureSliceView_eval (K : Fin D.mesh.count)
    (q : PressureDatum D R K ≃ Fin pressure)
    (a : Values (CVec packed) (CMat (L.cell K).vars (L.cell K).vars))
    (view : Values P (CVec packed)) (right : Bool) (w : Tensor P) :
    read (pressureSliceView L K (fun i => L.var K (pressureCoord D R (q.symm i))) a view right) w =
      fun o =>
        let d := pressureCoord D R (q.symm (o 0))
        let j := (L.var K).symm (o 1)
        let mat := decodeSquare (L.var K) (read a (read view w))
        if right then mat j d else mat d j := by
  funext o
  let i : Fin pressure := o 0
  let j : Fin (L.cell K).vars := o 1
  have eta : pairCoord i j = o := pairCoord_eta o
  rw [← eta]
  cases right with
  | false =>
    simp only [pressureSliceView, Bool.false_eq_true, ite_false, read_pipeMaps]
    rw [TreeCandidate.Packed.gather_read]
    change _ = read a (read view w)
      (pairCoord (L.var K (pressureCoord D R (q.symm i))) (L.var K ((L.var K).symm j)))
    rw [(L.var K).apply_symm_apply j]
    rfl
  | true =>
    simp only [pressureSliceView, ite_true, read_pipeMaps]
    rw [TreeCandidate.Packed.gather_read, read_pipeMaps, transpose_eval]
    change _ = read a (read view w)
      (pairCoord (L.var K ((L.var K).symm j)) (L.var K (pressureCoord D R (q.symm i))))
    rw [(L.var K).apply_symm_apply j]
    rfl

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
