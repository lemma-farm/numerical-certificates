import Translation.StepEndPieces
import Auxiliary.StepJoins

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (cellCount)
noncomputable section

/-- The chosen positive step edge is the first interior knot. -/
def edge (n d : ℕ) (w : Tensor (Data n d)) := knotTable n d w (vecCoord (0 : Fin (n+2)).succ)

theorem piece_derivative (w : Tensor (Data n d)) (j : Fin (n+2)) (o : ℕ) (x : ℝ) :
    (Polynomial.derivative^[o] ((decode n d w).piece j.val)).eval x =
      ∑ p : Fin (d+1), coefficients n d w (pairCoord j p)*jetValue o p.val x := by
  simp only [decode,j.isLt,↓reduceDIte,Polynomial.iterate_derivative_sum,Polynomial.eval_finsetSum,monomial_jet]

/-- One decoded witness supplies the knot list, the positive step edge and
both end pieces, with agreement through second order at every interior knot. -/
theorem isStepProfile (w : (certificate n d).witness) :
    IsStepProfile (decode n d w.val) (edge n d w.val) := by
  let S := decode n d w.val
  let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
  obtain ⟨_,h0,h1,mon⟩ := knot_geometry w
  change k 0 = 0 at h0
  change k (Fin.last _) = 1 at h1
  change StrictMono k at mon
  have count : cellCount S.breaks = n+2 := by change (List.ofFn k).length - 1 = _; rw [List.length_ofFn]; omega
  have br (i : Fin (n+3)) (v : ℝ) : S.breaks.getD i.val v = k i := by
    change (List.ofFn k).getD i.val v = _
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]
  let e := (0 : Fin (n+2)).succ
  change IsStepProfile S (k e)
  constructor
  · exact breaks_sorted w
  · change (List.ofFn k).head? = some 0
    rw [List.ofFn_succ]; exact congrArg some h0
  · change (List.ofFn k).getLast? = some 1
    rw [List.ofFn_succ_last]
    simpa only [List.getLast?_append,List.getLast?_singleton,Option.some_or] using congrArg some h1
  · intro i hi hcount o ho
    rw [count] at hcount
    let j : Fin (n+1) := ⟨i-1,by omega⟩
    have index : j.succ.val = i := by change i-1+1=i; omega
    rw [← index]
    rw [show j.succ.val-1 = j.castSucc.val by simp]
    have knot : S.breaks.getD j.succ.val 0 = k j.succ.castSucc := br j.succ.castSucc 0
    rw [knot]
    dsimp only [S]
    rw [piece_derivative,piece_derivative]
    exact join_rows w j o ho
  · exact List.mem_ofFn.mpr ⟨e,rfl⟩
  · exact h0 ▸ mon (show (0 : Fin (n+3)) < e by change (0 : ℕ) < 1; omega)
  · exact h1 ▸ mon (show e < Fin.last (n+2) by change 1 < n+2; omega)
  · intro i hi hb
    rw [count] at hi
    let j : Fin (n+2) := ⟨i,hi⟩
    rw [show i+1 = j.succ.val by rfl,br] at hb
    have le := mon.le_iff_le.mp hb
    have hz : i=0 := by change i+1 ≤ 1 at le; omega
    subst i
    exact (end_pieces w).1
  · let j := Fin.last (n+1)
    refine ⟨k j.castSucc,h1 ▸ mon (Fin.castSucc_lt_last _),?_⟩
    intro t ht _
    change (decode n d w.val).eval t = 1
    rw [eval_final_cell w t ht,(end_pieces w).2,Polynomial.eval_one]

end
end AlpogeBuckmaster.Translation.StepPhase
