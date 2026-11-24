import Translation.TreeCandidateProgramTools
import Auxiliary.RealNodeTables

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode TreeCandidate TreeCandidate.Program
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

private def placeRow (r : Fin rows) : Values (Vec terms) (Mat rows terms) :=
  tensorMap [v] =>
    letTensor out : Mat rows terms := ∑ᵀ (i,j) over [v[j] as x] => x * δ[i,.integer r.val];
    yieldTensors [out]

private def addRows : TensorMap [Mat rows terms,Mat rows terms] [Mat rows terms] :=
  tensorMap [a,b] =>
    letTensor out : Mat rows terms := ∑ᵀ (i,j) over [a[i,j] as x,b[i,j] as y] => x+y;
    yieldTensors [out]

private def zeroRows : Values P (Mat rows terms) :=
  tensorMap [_w] =>
    letTensor out : Mat rows terms := ∑ᵀ (_i,_j) over [] => 0;
    yieldTensors [out]

private def stackList (f : Fin rows → Values P (Vec terms)) (ids : List (Fin rows)) :
    Values P (Mat rows terms) :=
  ids.foldr (fun r tail => (((f r).pipeMaps (placeRow r)).pairMaps tail).pipeMaps addRows) zeroRows

/-- Assemble independent side-basis rows in the static key order. -/
def stackRows (f : Fin rows → Values P (Vec terms)) : Values P (Mat rows terms) :=
  stackList f (List.finRange rows)

private theorem placeRow_read (v : Tensor (Vec terms)) (r i : Fin rows) (j : Fin terms) :
    Program.read (placeRow r) v (pairCoord i j) = if i = r then v (vecCoord j) else 0 := by
  change (∑ u : Coord [terms], v u * gate i r * gate j (u 0)) = _
  rw [sumVector]
  change (∑ a : Fin terms, v (vecCoord a) * gate i r * gate j a) = _
  by_cases h : i = r <;> simp [gate_eq,h,mul_ite]

private theorem addRows_read (a b : Tensor (Mat rows terms)) (i : Fin rows) (j : Fin terms) :
    (addRows.eval (.cons a (.cons b .nil))).get .here (pairCoord i j) =
      a (pairCoord i j) + b (pairCoord i j) := by
  change (∑ u : Coord [rows,terms], ∑ v : Coord [rows,terms],
    (a u + b v) * gate i (u 0) * gate j (u 1) * gate i (v 0) * gate j (v 1)) = _
  simp_rw [sumMatrix]
  change (∑ r : Fin rows, ∑ s : Fin terms, ∑ t : Fin rows, ∑ v : Fin terms,
    (a (pairCoord r s)+b (pairCoord t v))*gate i r*gate j s*gate i t*gate j v) = _
  simp [gate_eq,mul_ite]

private theorem stackList_read (f : Fin rows → Values P (Vec terms)) (ids : List (Fin rows))
    (w : Tensor P) (i : Fin rows) (j : Fin terms) :
    Program.read (stackList f ids) w (pairCoord i j) =
      (ids.map (fun r => if i = r then Program.read (f r) w (vecCoord j) else 0)).sum := by
  induction ids with
  | nil =>
    change ((0 : ℤ) : ℝ) = 0
    norm_num
  | cons r ids ih =>
    let m := (f r).pipeMaps (placeRow r)
    let tail := stackList f ids
    change Program.read ((m.pairMaps tail).pipeMaps addRows) w (pairCoord i j) = _
    unfold Program.read
    rw [pipeMaps_eval, pairMaps_eval, readTuple m w, readTuple tail w]
    change ((addRows.eval (.cons (Program.read m w) (.cons (Program.read tail w) .nil))).get .here)
      (pairCoord i j) = _
    rw [addRows_read, read_pipeMaps, placeRow_read, List.map_cons, List.sum_cons]
    exact congrArg (fun x => (if i = r then Program.read (f r) w (vecCoord j) else 0) + x) ih

theorem stackRows_read (f : Fin rows → Values P (Vec terms)) (w : Tensor P)
    (i : Fin rows) (j : Fin terms) :
    Program.read (stackRows f) w (pairCoord i j) = Program.read (f i) w (vecCoord j) := by
  rw [stackRows,stackList_read]
  simp [← List.ofFn_id,List.map_ofFn,List.sum_ofFn]

private def asVector : Values R0 (Vec 1) :=
  tensorMap [x] =>
    letTensor out : Vec 1 := ∑ᵀ (_i) over [x] => x;
    yieldTensors [out]

private def firstColumn : Values (Mat rows 1) (Vec rows) :=
  tensorMap [m] =>
    letTensor out : Vec rows := ∑ᵀ (i) over [m[i,j] as x] => x;
    yieldTensors [out]

def stackScalars (f : Fin rows → Values P R0) : Values P (Vec rows) :=
  (stackRows (fun i => (f i).pipeMaps asVector)).pipeMaps firstColumn

private theorem firstColumn_read (t : Tensor (Mat rows 1)) (i : Fin rows) :
    Program.read firstColumn t (vecCoord i) = t (pairCoord i 0) := by
  change (∑ u : Coord [rows,1], t u * gate i (u 0)) = _
  rw [sumMatrix]
  change (∑ a : Fin rows, ∑ b : Fin 1, t (pairCoord a b)*gate i a) = _
  simp [gate_eq,mul_ite]

theorem stackScalars_read (f : Fin rows → Values P R0) (w : Tensor P) (i : Fin rows) :
    Program.read (stackScalars f) w (vecCoord i) =
      Program.read (f i) w (fun h => Fin.elim0 h) := by
  rw [stackScalars,read_pipeMaps,firstColumn_read,stackRows_read,read_pipeMaps]
  change (∑ u : Coord [], Program.read (f i) w u) = _
  have one (u : Coord []) : u = fun h => Fin.elim0 h := by funext h; exact Fin.elim0 h
  simp [Coord, one]

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
