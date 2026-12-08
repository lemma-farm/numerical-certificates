import Translation.JetSplineData
import Mathlib.Data.List.GetD

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (cellIndex)
noncomputable section

theorem axis_knot (a : Axis) (w : Tensor (Vec n)) (offset : ℕ) (i : Fin (a.cells+1)) :
    (a.decode w offset).breaks.getD i.val 0 = vectorEntry w (offset+i.val) := by
  change (List.ofFn _).getD _ _ = _
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]

private theorem cellIndex_ofFn (knots : Fin (n+2) → ℝ) (z : ℝ) :
    cellIndex (List.ofFn knots) z =
      ((List.ofFn fun j : Fin n => knots j.succ.castSucc).filter (fun b => decide (b ≤ z))).length := by
  unfold cellIndex
  rw [List.ofFn_succ]
  change ((List.ofFn (fun j : Fin (n+1) => knots j.succ)).dropLast.filter _).length = _
  rw [List.ofFn_succ_last, List.dropLast_concat]
  rfl

/-- On a sorted grid the paper counts exactly the interior knots at or below
the query. Its chosen cell contains the query even at the final endpoint. -/
theorem cellIndex_bracket (knots : Fin (n+2) → ℝ) (mono : StrictMono knots) (z : ℝ)
    (lo : knots 0 ≤ z) (hi : z ≤ knots (Fin.last _)) :
    ∃ i : Fin (n+1), cellIndex (List.ofFn knots) z = i.val ∧
      knots i.castSucc ≤ z ∧ z ≤ knots i.succ := by
  induction n with
  | zero =>
    exact ⟨0, by rw [cellIndex_ofFn]; simp, lo, hi⟩
  | succ n ih =>
    let g (j : Fin (n+2)) := knots j.castSucc
    by_cases tail : g (Fin.last (n+1)) ≤ z
    · refine ⟨Fin.last (n+1), ?_, tail, hi⟩
      rw [cellIndex_ofFn, List.filter_eq_self.mpr ?_, List.length_ofFn, Fin.val_last]
      intro b hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      exact decide_eq_true ((mono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ))).trans tail)
    · obtain ⟨i,idx,l,r⟩ := ih g (mono.comp Fin.strictMono_castSucc) lo (le_of_not_ge tail)
      refine ⟨i.castSucc, ?_, l, r⟩
      rw [cellIndex_ofFn] at idx ⊢
      rw [List.ofFn_succ_last, List.filter_append, List.length_append]
      simpa [g, tail] using idx

/-- Convert the paper's selector to a valid packed cell index using just the
axis certificate. The seed is normalized in the physical knots of that cell. -/
theorem selected_cell (a : Axis) (w : Tensor (Vec m)) (offset : ℕ) (low high z : ℝ)
    (axis : IsJetAxis (a.decode w offset) low high) (span : low < high)
    (hz : z ∈ Set.Icc low high) :
    ∃ i : Fin a.cells, cellIndex (a.decode w offset).breaks z = i.val ∧
      (a.decode w offset).breaks.getD i.val 0 ≤ z ∧
      z ≤ (a.decode w offset).breaks.getD (i.val+1) 0 := by
  let f (j : Fin (a.cells+1)) := vectorEntry w (offset+j.val)
  have first : f 0 = low := by
    have h := axis.first
    change (List.ofFn f).head? = some low at h
    simpa [List.ofFn_succ] using h
  have last : f (Fin.last _) = high := by
    have h := axis.last
    change (List.ofFn f).getLast? = some high at h
    simpa only [List.ofFn_succ_last,List.getLast?_append,List.getLast?_singleton,Option.some_or,
      Option.some.injEq] using h
  have mono : StrictMono f := List.pairwise_ofFn.mp axis.sorted
  have positive : 0 < a.cells := by
    by_contra! h
    have same : (0 : Fin (a.cells+1)) = Fin.last _ := Fin.ext (by simp; omega)
    exact span.ne (first.symm.trans ((congrArg f same).trans last))
  have general (n : ℕ) (g : Fin (n+1) → ℝ) (pos : 0<n) (hm : StrictMono g)
      (hl : g 0 ≤ z) (hu : z ≤ g (Fin.last _)) :
      ∃ i : Fin n, cellIndex (List.ofFn g) z = i.val ∧ g i.castSucc ≤ z ∧ z ≤ g i.succ := by
    cases n with
    | zero => omega
    | succ n => exact cellIndex_bracket g hm z hl hu
  obtain ⟨i,idx,l,r⟩ := general a.cells f positive mono (first ▸ hz.1) (last ▸ hz.2)
  exact ⟨i,idx,(axis_knot a w offset i.castSucc).symm ▸ l,(axis_knot a w offset i.succ).symm ▸ r⟩

end
end AlpogeBuckmaster.Translation.JetSpline
