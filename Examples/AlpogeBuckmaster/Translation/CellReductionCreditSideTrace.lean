import Translation.CellReductionCreditPlanarChecks
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.CellReductionCredit
open NumericalCertificates RealNode Breakdown.CertCell
open CellCalculusRecord (PatchLayout)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private read from Translation.CellReductionCreditPlanar
open private readTuple from Translation.CellReductionCreditPlanarChecks
noncomputable section

private def putRow (dst : Fin n) (src : Fin m) : TensorMap [Mat m d] [Mat n d] :=
  tensorMap [A] =>
    letTensor selected : Mat n d := ∑ᵀ (i,j) over [A[a,j] as x] =>
      δ[a,.integer src.val] * x * δ[i,.integer dst.val];
    yieldTensors [selected]

private theorem putRow_eval (dst : Fin n) (src : Fin m) (A : Tensor (Mat m d))
    (i : Fin n) (j : Fin d) :
    ((putRow dst src).eval (.cons A .nil)).get .here (pairCoord i j) =
      if i = dst then A (pairCoord src j) else 0 := by
  change (∑ u : Coord [m,d], gate (u 0) src * A u * gate i dst * gate j (u 1)) = _
  simp only [sumMatrix]
  change (∑ a : Fin m, ∑ b : Fin d, gate a src * A (pairCoord a b) * gate i dst * gate j b) = _
  simp [gate_eq,ite_mul,mul_ite]

private def addMat (n d : ℕ) : TensorMap [Mat n d,Mat n d] [Mat n d] :=
  tensorMap [A,B] =>
    letTensor C : Mat n d := ∑ᵀ (i,j) over [A[i,j] as a,B[i,j] as b] => a + b;
    yieldTensors [C]

private theorem addMat_eval (A B : Tensor (Mat n d)) (i : Fin n) (j : Fin d) :
    ((addMat n d).eval (.cons A (.cons B .nil))).get .here (pairCoord i j) =
      A (pairCoord i j) + B (pairCoord i j) := by
  change (∑ a : Coord [n,d], ∑ b : Coord [n,d], (A a+B b)*
    gate i (a 0)*gate j (a 1)*gate i (b 0)*gate j (b 1)) = _
  simp only [sumMatrix]
  change (∑ a : Fin n, ∑ b : Fin d, ∑ c : Fin n, ∑ e : Fin d,
    (A (pairCoord a b)+B (pairCoord c e))*gate i a*gate j b*gate i c*gate j e) = _
  simp [gate_eq,mul_ite]

private def sumMat (f : α → TensorMap [P] [Mat n d]) : List α → TensorMap [P] [Mat n d]
  | [] => tensorMap [_w] => letTensor A : Mat n d := ∑ᵀ (i,j) over [] => 0; yieldTensors [A]
  | a :: rest => ((f a).pairMaps (sumMat f rest)).pipeMaps (addMat n d)

private theorem sumMat_eval (f : α → TensorMap [P] [Mat n d]) (xs : List α) (w : Tensor P)
    (i : Fin n) (j : Fin d) :
    read (sumMat f xs) w (pairCoord i j) = (xs.map fun a => read (f a) w (pairCoord i j)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change ((sumMat f (a :: xs)).eval (.cons w .nil)).get .here (pairCoord i j) = _
    rw [sumMat, pipeMaps_eval, pairMaps_eval, readTuple (f a), readTuple (sumMat f xs)]
    change ((addMat n d).eval (.cons (read (f a) w) (.cons (read (sumMat f xs) w) .nil))).get .here
      (pairCoord i j) = _
    rw [addMat_eval, ih]
    rfl

/-- Gather the side coefficients in patch datum order, using the same
incidence map as the decoded physical patch. -/
def sideTraceProjection (p : PatchLayout P) : TensorMap [P] [Mat p.dataCount (p.dr+4)] :=
  sumMat (fun a : Fin p.dataCount => (p.sideCoef (p.dataOf a).1).pipeMaps (putRow a (p.dataOf a).2))
    (List.finRange p.dataCount)

theorem sideTraceProjection_eval (p : PatchLayout P) (w : Tensor P) :
    read (sideTraceProjection p) w =
      CreditPatch.segmentTraceTable p.shape (p.dr+4) (p.tables w).side := by
  funext o
  let i : Fin p.dataCount := o 0
  let j : Fin (p.dr+4) := o 1
  have coords : pairCoord i j = o := by
    funext x
    exact Fin.cases rfl (fun y => Fin.cases rfl (fun z => z.elim0) y) x
  rw [← coords]
  unfold sideTraceProjection
  rw [sumMat_eval]
  let coeff (a : Fin p.dataCount) := (p.tables w).side (p.dataOf a).1 (pairCoord (p.dataOf a).2 j)
  have data (a : Fin p.dataCount) :
      read ((p.sideCoef (p.dataOf a).1).pipeMaps (putRow (d := p.dr+4) a (p.dataOf a).2)) w
        (pairCoord i j) = if i = a then coeff a else 0 := by
    change (((p.sideCoef (p.dataOf a).1).pipeMaps (putRow a (p.dataOf a).2)).eval
      (.cons w .nil)).get .here (pairCoord i j) = _
    rw [pipeMaps_eval,readTuple (p.sideCoef (p.dataOf a).1),putRow_eval]
    rfl
  simp only [data,← List.ofFn_id,List.map_ofFn,List.sum_ofFn,Function.comp_apply,id_eq]
  change (∑ a, if i = a then coeff a else 0) = coeff i
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ,ite_true]

end
end AlpogeBuckmaster.Translation.CellReductionCredit
