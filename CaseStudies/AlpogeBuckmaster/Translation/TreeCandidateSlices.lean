import Certificate.TreeCandidateSlices
import Translation.TreeCandidateProgramTools
import Auxiliary.TreePivot
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree
open TensorMap (pipeMaps_eval pairMaps_eval)
open private stackList from Certificate.TreeCandidateSlices
noncomputable section

private theorem intGate_eq (i j : Fin n) :
    (if (i.val : ℤ) - j.val = 0 then (1 : ℤ) else 0) = if i = j then 1 else 0 := by
  simp [sub_eq_zero, Fin.ext_iff.symm]

theorem formAt_read (a : Tensor (NodeColumns nodes rows cols)) (node : Fin nodes)
    (i : Fin rows) (j : Fin cols) :
    read (formAt node) a (pairCoord i j) = a (formCoord node i j) := by
  change (∑ o : Coord [nodes,rows,cols],
    a o * gate (o 0) node * gate i (o 1) * gate j (o 2)) = _
  rw [sumForms]
  change (∑ l : Fin nodes, ∑ r : Fin rows, ∑ c : Fin cols,
    a (formCoord l r c) * gate l node * gate i r * gate j c) = _
  simp [gate_eq, mul_ite]

theorem realRowAt_read (a : Tensor (Mat rows cols)) (node : Fin rows) (j : Fin cols) :
    read (realRowAt node) a (vecCoord j) = a (pairCoord node j) := by
  change (∑ o : Coord [rows,cols], a o * gate (o 0) node * gate j (o 1)) = _
  rw [sumMatrix]
  change (∑ r : Fin rows, ∑ c : Fin cols, a (pairCoord r c) * gate r node * gate j c) = _
  simp [gate_eq, mul_ite]

theorem flagRowAt_read (a : Tensor ⟨.int,[rows,cols]⟩) (node : Fin rows) (j : Fin cols) :
    read (flagRowAt node) a (vecCoord j) = a (pairCoord node j) := by
  change (∑ o : Coord [rows,cols], a o *
    (if ((o 0).val : ℤ) - node.val = 0 then 1 else 0) *
    (if (j.val : ℤ) - (o 1).val = 0 then 1 else 0)) = _
  rw [sumMatrix]
  change (∑ r : Fin rows, ∑ c : Fin cols, a (pairCoord r c) *
    (if (r.val : ℤ) - node.val = 0 then 1 else 0) *
    (if (j.val : ℤ) - c.val = 0 then 1 else 0)) = _
  simp [intGate_eq, mul_ite]

private theorem placeForm_read (a : Tensor (Mat width width)) (l k : Fin leaves) (i j : Fin width) :
    read (placeForm l) a (formCoord k i j) = if k = l then a (pairCoord i j) else 0 := by
  change (∑ o : Coord [width,width], a o * gate k l * gate i (o 0) * gate j (o 1)) = _
  rw [sumMatrix]
  change (∑ r : Fin width, ∑ c : Fin width, a (pairCoord r c) * gate k l * gate i r * gate j c) = _
  by_cases h : k = l <;> simp [gate_eq, h, mul_ite]

private theorem addForms_read (a b : Tensor (Forms leaves width)) (k : Fin leaves) (i j : Fin width) :
    ((addForms.eval (.cons a (.cons b .nil))).get .here) (formCoord k i j) =
      a (formCoord k i j) + b (formCoord k i j) := by
  change (∑ u : Coord [leaves,width,width], ∑ v : Coord [leaves,width,width],
    (a u + b v) * gate k (u 0) * gate i (u 1) * gate j (u 2) *
      gate k (v 0) * gate i (v 1) * gate j (v 2)) = _
  simp_rw [sumForms]
  change (∑ r : Fin leaves, ∑ s : Fin width, ∑ t : Fin width,
    ∑ r' : Fin leaves, ∑ s' : Fin width, ∑ t' : Fin width,
      (a (formCoord r s t) + b (formCoord r' s' t')) * gate k r * gate i s * gate j t *
        gate k r' * gate i s' * gate j t') = _
  simp [gate_eq, mul_ite]

private theorem stackList_read (maps : Fin leaves → Values P (Mat width width)) (ls : List (Fin leaves))
    (w : Tensor P) (k : Fin leaves) (i j : Fin width) :
    read (stackList maps ls) w (formCoord k i j) =
      (ls.map (fun l => if k = l then read (maps l) w (pairCoord i j) else 0)).sum := by
  induction ls with
  | nil =>
    change ((0 : ℤ) : ℝ) = 0
    norm_num
  | cons l ls ih =>
    let m := (maps l).pipeMaps (placeForm l)
    let tail := stackList maps ls
    change read ((m.pairMaps tail).pipeMaps addForms) w (formCoord k i j) = _
    unfold read
    rw [pipeMaps_eval, pairMaps_eval, readTuple m, readTuple tail]
    change ((addForms.eval (.cons (read m w) (.cons (read tail w) .nil))).get .here)
      (formCoord k i j) = _
    rw [addForms_read, read_pipeMaps, placeForm_read, List.map_cons, List.sum_cons]
    exact congrArg (fun x => (if k = l then read (maps l) w (pairCoord i j) else 0) + x) ih

theorem stackForms_read (maps : Fin leaves → Values P (Mat width width)) (w : Tensor P)
    (k : Fin leaves) (i j : Fin width) :
    read (stackForms maps) w (formCoord k i j) = read (maps k) w (pairCoord i j) := by
  rw [stackForms, stackList_read]
  simp [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
