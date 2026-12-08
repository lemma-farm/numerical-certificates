import Translation.AssemblyEntryChecksNativeWeights

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open private sum3 from Translation.AssemblyEntryChecksNativeWeights
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

variable {rows modes : ℕ}

private def placeGram (a : Fin modes) : Values (CMat rows rows) (GramStack modes rows) :=
  tensorMap [matrix] =>
    letTensor entry : GramStack modes rows := ∑ᵀ (b,i,j) over [matrix[i,j] as z] =>
      z * δ[b,.integer a.val];
    yieldTensors [entry]

private theorem placeGram_eval (a : Fin modes) (mat : Tensor (CMat rows rows))
    (b : Fin modes) (i j : Fin rows) :
    read (placeGram a) mat (gramCoord b i j) = if b = a then mat (pairCoord i j) else 0 := by
  change (∑ u : Coord [rows,rows], mat u * gateC b a * gateC i (u 0) * gateC j (u 1)) = _
  rw [sumMatrix]
  change (∑ x : Fin rows, ∑ y : Fin rows, mat (pairCoord x y) * gateC b a * gateC i x * gateC j y) = _
  by_cases h : b = a <;> simp [gateC_eq, h, mul_ite]

private def addGram : TensorMap [GramStack modes rows, GramStack modes rows] [GramStack modes rows] :=
  tensorMap [a,b] =>
    letTensor entry : GramStack modes rows := ∑ᵀ (k,i,j) over [a[k,i,j] as x,b[k,i,j] as y] => x+y;
    yieldTensors [entry]

private theorem addGram_eval (a b : Tensor (GramStack modes rows)) (mode : Fin modes) (i j : Fin rows) :
    (addGram.eval (.cons a (.cons b .nil))).get .here (gramCoord mode i j) =
      a (gramCoord mode i j) + b (gramCoord mode i j) := by
  change (∑ u : Coord [modes,rows,rows], ∑ v : Coord [modes,rows,rows], (a u+b v) *
    gateC mode (u 0) * gateC i (u 1) * gateC j (u 2) *
    gateC mode (v 0) * gateC i (v 1) * gateC j (v 2)) = _
  simp_rw [sum3]
  change (∑ x : Fin modes, ∑ y : Fin rows, ∑ z : Fin rows, ∑ k : Fin modes, ∑ l : Fin rows, ∑ t : Fin rows,
    (a (gramCoord x y z)+b (gramCoord k l t)) *
      gateC mode x * gateC i y * gateC j z * gateC mode k * gateC i l * gateC j t) = _
  simp [gateC_eq, mul_ite]

private def zeroGram : Values P (GramStack modes rows) :=
  tensorMap [_w] =>
    letTensor g : GramStack modes rows := ∑ᵀ (_a,_i,_j) over [] => 0;
    yieldTensors [g]

private def stackList (mats : Fin modes → Values P (CMat rows rows)) (ls : List (Fin modes)) :
    Values P (GramStack modes rows) :=
  ls.foldr (fun mode g => (((mats mode).pipeMaps (placeGram mode)).pairMaps g).pipeMaps addGram) zeroGram

def stackGrams (mats : Fin modes → Values P (CMat rows rows)) : Values P (GramStack modes rows) :=
  stackList mats (List.finRange modes)

private theorem stackList_eval (mats : Fin modes → Values P (CMat rows rows))
    (ls : List (Fin modes)) (w : Tensor P) (mode : Fin modes) (i j : Fin rows) :
    read (stackList mats ls) w (gramCoord mode i j) =
      (ls.map fun a => if mode = a then read (mats a) w (pairCoord i j) else 0).sum := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    change read ((((mats a).pipeMaps (placeGram a)).pairMaps (stackList mats ls)).pipeMaps addGram) w
      (gramCoord mode i j) = _
    rw [read_pairKernel, addGram_eval, read_pipeMaps, placeGram_eval, ih]
    rfl

theorem stackGrams_eval (mats : Fin modes → Values P (CMat rows rows))
    (w : Tensor P) (mode : Fin modes) (i j : Fin rows) :
    read (stackGrams mats) w (gramCoord mode i j) = read (mats mode) w (pairCoord i j) := by
  rw [stackGrams, stackList_eval, ← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  simp [Function.comp_apply]

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
