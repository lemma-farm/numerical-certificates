import Certificate.JetSelected
import Translation.JetCellSelection

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (cellIndex)
open private cellIndex_ofFn from Translation.JetCellSelection
noncomputable section

theorem nonnegativeSide_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (u : Expr V .real) : (nonnegativeSide u).eval env = if 0 ≤ u.eval env then 1 else 0 := by
  let v := u.eval env
  change (1 : ℝ) - (Real.sqrt (v^2)-v)/(2*Real.sqrt (v^2)) = _
  rw [Real.sqrt_sq_eq_abs]
  change _ = if 0 ≤ v then 1 else 0
  by_cases h : 0 ≤ v
  · simp [h, abs_of_nonneg h]
  · have neg := lt_of_not_ge h
    rw [if_neg h, abs_of_neg neg]
    field_simp [neg.ne] <;> ring

/-- The half-open physical intervals select the exact cell, including
unrestricted queries below or above the chart. -/
theorem selected_index (knots : Fin (n+2) → ℝ) (mono : StrictMono knots) (z : ℝ) :
    ∃ i : Fin (n+1), cellIndex (List.ofFn knots) z = i.val ∧
      (i.val = 0 ∨ knots i.castSucc ≤ z) ∧ (i.val = n ∨ z < knots i.succ) := by
  induction n with
  | zero =>
    exact ⟨0, by rw [cellIndex_ofFn]; simp, Or.inl rfl, Or.inl rfl⟩
  | succ n ih =>
    let g (j : Fin (n+2)) := knots j.castSucc
    by_cases tail : g (Fin.last (n+1)) ≤ z
    · refine ⟨Fin.last (n+1), ?_, Or.inr tail, Or.inl rfl⟩
      rw [cellIndex_ofFn, List.filter_eq_self.mpr ?_, List.length_ofFn, Fin.val_last]
      intro b hb
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
      exact decide_eq_true ((mono.monotone (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j.succ))).trans tail)
    · obtain ⟨i,idx,l,r⟩ := ih g (mono.comp Fin.strictMono_castSucc)
      refine ⟨i.castSucc, ?_, l, Or.inr ?_⟩
      · rw [cellIndex_ofFn] at idx ⊢
        rw [List.ofFn_succ_last, List.filter_append, List.length_append]
        simpa [g, tail] using idx
      · rcases r with last | bound
        · have hi : i.succ = Fin.last (n+1) := Fin.ext (by simp [last])
          have ht := lt_of_not_ge tail
          rw [← hi] at ht
          exact ht
        · exact bound

theorem selected_axis (a : Axis) (w : Tensor (Vec m)) (offset : ℕ)
    (pos : 0 < a.cells) (mono : (a.decode w offset).breaks.Pairwise (· < ·)) (z : ℝ) :
    let A := a.decode w offset
    let b (j : Fin (a.cells+1)) := vectorEntry w (offset+j.val)
    ∃ i : Fin a.cells, cellIndex A.breaks z = i.val ∧
      ∀ j : Fin a.cells, (j.val = 0 ∨ b j.castSucc ≤ z) ∧ (j.val = a.cells-1 ∨ z < b j.succ) ↔ j = i := by
  intro A b
  have strict : StrictMono b := List.pairwise_ofFn.mp mono
  have ex {c : ℕ} (hc : 0 < c) (f : Fin (c+1) → ℝ) (hf : StrictMono f) :
      ∃ i : Fin c, cellIndex (List.ofFn f) z = i.val ∧
        (i.val = 0 ∨ f i.castSucc ≤ z) ∧ (i.val = c-1 ∨ z < f i.succ) := by
    cases c with
    | zero => omega
    | succ c => exact selected_index f hf z
  obtain ⟨i,idx,lo,hi⟩ := ex pos b strict
  refine ⟨i,idx,fun j => ⟨?_,fun e => e.symm ▸ ⟨lo,hi⟩⟩⟩
  intro h
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · have low : b i.castSucc ≤ z := lo.resolve_left (by have := (show j.val < i.val from lt); omega)
    have high : z < b j.succ := h.2.resolve_left (by have := (show j.val < i.val from lt); omega)
    exact high.not_ge ((strict.monotone (by have := (show j.val < i.val from lt); apply Fin.le_iff_val_le_val.mpr; change j.val+1 ≤ i.val; omega)).trans low)
  · have low : b j.castSucc ≤ z := h.1.resolve_left (by have := (show i.val < j.val from gt); omega)
    have high : z < b i.succ := hi.resolve_left (by have := (show i.val < j.val from gt); omega)
    exact high.not_ge ((strict.monotone (by have := (show i.val < j.val from gt); apply Fin.le_iff_val_le_val.mpr; change i.val+1 ≤ j.val; omega)).trans low)

end
end AlpogeBuckmaster.Translation.JetSpline
