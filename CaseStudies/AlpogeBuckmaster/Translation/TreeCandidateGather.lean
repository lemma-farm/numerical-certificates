import Translation.TreeCandidateIntVector
import Translation.TreeCandidateProgramTools
import Translation.TreeCandidatePack
import Translation.TreeRowConditions
import Translation.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates TreeCandidate.Program
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def gatherKernel (m n r c : ℕ) :
    TensorMap [CMat m n, Flags r, Flags c] [CMat r c] :=
  tensorMap [matrix, row, col] =>
    letTensor gathered : CMat r c := ∑ᵀ (i,j) over [matrix[a,b] as z,row[i] as x,col[j] as y] =>
      z * δ[a,x] * δ[b,y];
    yieldTensors [gathered]

/-- Select rows and columns of one matrix from the packed tree. -/
def gather (a : Values (CVec total) (CMat m n)) (row : Fin r → Fin m) (col : Fin c → Fin n) :
    Values (CVec total) (CMat r c) :=
  (collect (.cons a (.cons (intVector (fun i => (row i).val))
    (.cons (intVector (fun j => (col j).val)) .nil)))).pipeMaps (gatherKernel m n r c)

set_option maxHeartbeats 450000 in
private theorem gatherKernel_read (a : Tensor (CMat m n)) (row : Fin r → Fin m)
    (col : Fin c → Fin n) (i : Fin r) (j : Fin c) :
    ((gatherKernel m n r c).eval (.cons a (.cons (fun u => (row (u 0)).val)
      (.cons (fun u => (col (u 0)).val) .nil)))).get .here (pairCoord i j) =
      a (pairCoord (row i) (col j)) := by
  change (∑ u : Coord [m,n], ∑ v : Coord [r], ∑ w : Coord [c],
    a u * gateC (u 0) (row (v 0)) * gateC (u 1) (col (w 0)) *
      gateC i (v 0) * gateC j (w 0)) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ x : Fin m, ∑ y : Fin n, ∑ u : Fin r, ∑ v : Fin c,
    a (pairCoord x y) * gateC x (row u) * gateC y (col v) *
      gateC i u * gateC j v) = _
  simp [gateC_eq, mul_ite]

set_option maxHeartbeats 450000 in
theorem gather_read (a : Values (CVec total) (CMat m n)) (row : Fin r → Fin m)
    (col : Fin c → Fin n) (w : Tensor (CVec total)) (i : Fin r) (j : Fin c) :
    Program.read (gather a row col) w (pairCoord i j) = Program.read a w (pairCoord (row i) (col j)) := by
  unfold gather Program.read
  rw [TensorMap.pipeMaps_eval]
  simp only [collect_cons_eval]
  have hr : Program.read (intVector (fun i => (row i).val)) w = fun u : Coord [r] => ((row (u 0)).val : ℤ) :=
    intVector_read _ _
  have hc : Program.read (intVector (fun i => (col i).val)) w = fun u : Coord [c] => ((col (u 0)).val : ℤ) :=
    intVector_read _ _
  rw [hr, hc]
  exact gatherKernel_read _ row col i j

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

def rowVectorMap (s : Layout R) (c : Codes s) (K : Fin D.mesh.count)
    (row : TreeGauge.CellVariable R K ≃ Fin variableCount) :
    Values (Data s c) (CMat variableCount s.slaved) :=
  gather (embeddingMap s c) (fun i => s.embeddingRow ⟨K,.inl (.inl (row.symm i))⟩)
    (fun j => finSumFinEquiv (.inl j))

/-- The row transport uses the slaved columns of the exact tree embedding. -/
theorem rowVectorMap_at (s : Layout R) (c : Codes s) (w : Tensor (Data s c))
    (l : TreeRowConditions.RowLayout s (tables s c w)) (K : Fin D.mesh.count)
    (row : TreeGauge.CellVariable R K ≃ Fin variableCount) (a : TreeGauge.CellVariable R K)
    (j : Fin s.slaved) :
    Program.read (rowVectorMap s c K row) w (pairCoord (row a) j) =
      (TreeRowConditions.decodeRows s (tables s c w) l).rowVec K a j := by
  rw [rowVectorMap, gather_read, row.symm_apply_apply]
  unfold Assembly.RowEntry.rowVec
  exact (ite_eq_left (Finset.mem_univ j)).symm

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
