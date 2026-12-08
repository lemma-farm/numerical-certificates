import Translation.AssemblyEliminationBandProjection

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def zeroMatrix : Values P (CMat r c) :=
  tensorMap [_w] =>
    letTensor out : CMat r c := ∑ᵀ (i,j) over [] => Expr.pair 0 0;
    yieldTensors [out]

def addMatrix (r c : ℕ) : TensorMap [CMat r c,CMat r c] [CMat r c] :=
  tensorMap [a,b] =>
    letTensor out : CMat r c := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x+y;
    yieldTensors [out]

theorem addMatrix_eval (a b : Tensor (CMat r c)) (i : Fin r) (j : Fin c) :
    ((addMatrix r c).eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) + b (pairCoord i j) := by
  change (∑ u : Coord [r,c], ∑ v : Coord [r,c],
    (a u + b v) * gateC i (u 0) * gateC j (u 1) * gateC i (v 0) * gateC j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ x : Fin r, ∑ y : Fin c, ∑ t : Fin r, ∑ s : Fin c,
    (a (pairCoord x y) + b (pairCoord t s)) * gateC i x * gateC j y * gateC i t * gateC j s) = _
  simp [gateC_eq, mul_ite]

private def placeEntry (i : Fin r) (j : Fin c) : Values C0 (CMat r c) :=
  tensorMap [z] =>
    letTensor out : CMat r c := ∑ᵀ (x,y) over [z] => δ[x,.integer i.val] * δ[y,.integer j.val] * z;
    yieldTensors [out]

private theorem placeEntry_at (i x : Fin r) (j y : Fin c) (a : Tensor C0) :
    TreeCandidate.Program.read (placeEntry i j) a (pairCoord x y) =
      if x = i ∧ y = j then a (fun t => Fin.elim0 t) else 0 := by
  let z : Coord [] := fun i => Fin.elim0 i
  let _ : Unique (Coord []) := ⟨⟨z⟩,fun x => funext fun i => Fin.elim0 i⟩
  change (∑ u : Coord [], gateC x i * gateC y j * a u) = _
  rw [Fintype.sum_unique]
  change gateC x i * gateC y j * a z = _
  by_cases hx : x = i <;> by_cases hy : y = j <;> simp [gateC_eq, hx, hy, z]

def sumMatrixMaps (xs : List (Values P (CMat r c))) : Values P (CMat r c) :=
  xs.foldr (fun a b => (a.pairMaps b).pipeMaps (addMatrix r c)) zeroMatrix

theorem sumMatrixMaps_at (xs : List (Values P (CMat r c))) (w : Tensor P) (i : Fin r) (j : Fin c) :
    TreeCandidate.Program.read (sumMatrixMaps xs) w (pairCoord i j) =
      (xs.map fun f => TreeCandidate.Program.read f w (pairCoord i j)).sum := by
  induction xs with
  | nil => rfl
  | cons m rest ih =>
    change TreeCandidate.Program.read ((m.pairMaps (sumMatrixMaps rest)).pipeMaps (addMatrix r c)) w
      (pairCoord i j) = _
    rw [read_pairKernel]
    have eq := addMatrix_eval (TreeCandidate.Program.read m w)
      (TreeCandidate.Program.read (sumMatrixMaps rest) w) i j
    rw [ih] at eq
    exact eq

/-- Assemble the finite matrix of scalar expressions, retaining its native ordering. -/
def matrixEntries (f : Fin r → Fin c → Values P C0) : Values P (CMat r c) :=
  sumMatrixMaps ((List.finRange r).map fun i =>
    sumMatrixMaps ((List.finRange c).map fun j => (f i j).pipeMaps (placeEntry i j)))

theorem matrixEntries_at (f : Fin r → Fin c → Values P C0) (w : Tensor P) (i : Fin r) (j : Fin c) :
    TreeCandidate.Program.read (matrixEntries f) w (pairCoord i j) =
      TreeCandidate.Program.read (f i j) w (fun t => Fin.elim0 t) := by
  rw [matrixEntries, sumMatrixMaps_at]
  simp only [List.map_map]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  calc
    _ = ∑ x : Fin r, ∑ y : Fin c,
        if i = x ∧ j = y then TreeCandidate.Program.read (f x y) w (fun t => Fin.elim0 t) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change TreeCandidate.Program.read (sumMatrixMaps ((List.finRange c).map
        (fun y => (f x y).pipeMaps (placeEntry x y)))) w (pairCoord i j) = _
      rw [sumMatrixMaps_at]
      simp only [List.map_map]
      rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
      apply Finset.sum_congr rfl
      intro y _
      change TreeCandidate.Program.read ((f x y).pipeMaps (placeEntry x y)) w (pairCoord i j) = _
      rw [read_pipeMaps]
      exact placeEntry_at x i y j _
    _ = _ := by simp [ite_and]

end
end AlpogeBuckmaster.Translation.AssemblyElimination
