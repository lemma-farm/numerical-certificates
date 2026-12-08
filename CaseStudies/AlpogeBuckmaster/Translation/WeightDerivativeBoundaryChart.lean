import Translation.WeightDerivativeBoundary
import Translation.JetCellSelection

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open Breakdown Breakdown.CellCert.GivenFields Breakdown.CertCell.Instance
open Filter Set
open scoped ContDiff Topology

noncomputable section

private theorem axis_length {l : List ℝ} (h₀ : l.head? = some 0)
    (h₁ : l.getLast? = some 1) : 2 ≤ l.length := by
  match l, h₀, h₁ with
  | [], h₀, _ => simp at h₀
  | [a], h₀, h₁ => simp_all
  | _ :: _ :: _, _, _ => simp

/-- The paper selector chooses one of the closed intervals containing the query. -/
theorem cellIndex_closedInterval {l : List ℝ} (hs : l.Pairwise (· < ·))
    (h₀ : l.head? = some 0) (h₁ : l.getLast? = some 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    cellIndex l t < cellCount l ∧ t ∈ Icc (l.getD (cellIndex l t) 0)
      (l.getD (cellIndex l t + 1) 0) := by
  have hlen := axis_length h₀ h₁
  obtain ⟨n, hn⟩ : ∃ n, l.length = n + 2 := ⟨l.length - 2, by omega⟩
  let g : Fin (n + 2) → ℝ := fun j => l[j.val]'(by have := j.isLt; omega)
  have eq : List.ofFn g = l := by
    apply List.ext_getElem
    · simpa using hn.symm
    · intro i hi h'i
      rw [List.getElem_ofFn]
  have mono : StrictMono g := List.pairwise_ofFn.mp (eq.symm ▸ hs)
  have first : g 0 = 0 := by
    have h : (List.ofFn g).head? = some 0 := eq.symm ▸ h₀
    simpa [List.ofFn_succ] using h
  have last : g (Fin.last (n + 1)) = 1 := by
    have h : (List.ofFn g).getLast? = some 1 := eq.symm ▸ h₁
    simpa only [List.ofFn_succ_last, List.getLast?_append, List.getLast?_singleton,
      Option.some_or, Option.some.injEq] using h
  obtain ⟨i, hidx, lo, hi⟩ :=
    JetSpline.cellIndex_bracket g mono t (first ▸ ht.1) (last ▸ ht.2)
  rw [eq] at hidx
  rw [hidx]
  have hleft : i.val < l.length := by omega
  have hright : i.val + 1 < l.length := by omega
  refine ⟨by unfold cellCount; omega, ?_⟩
  rw [mem_Icc, List.getD_eq_getElem _ _ hleft, List.getD_eq_getElem _ _ hright]
  exact ⟨lo, hi⟩

private theorem next_le_knot {l : List ℝ} (hs : l.Pairwise (· < ·)) {i : ℕ}
    (hi : i < cellCount l) {s t : ℝ} (hm : s ∈ l) (h : l.getD i 0 ≤ t) (ht : t < s) :
    l.getD (i + 1) 1 ≤ s := by
  have hil : i + 1 < l.length := by unfold cellCount at hi; omega
  have hi' : i < l.length := by omega
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hm
  rw [List.getD_eq_getElem _ _ hi'] at h
  rw [List.getD_eq_getElem _ _ hil]
  have hji : i < j := by
    by_contra! hji
    have hle : l[j] ≤ l[i] := by
      rcases lt_or_eq_of_le hji with hlt | rfl
      · exact (List.pairwise_iff_getElem.mp hs j i hj hi' hlt).le
      · rfl
    exact (ht.trans_le hle).not_ge h
  rcases lt_or_eq_of_le (Nat.succ_le_iff.mpr hji) with hlt | he
  · exact (List.pairwise_iff_getElem.mp hs (i + 1) j hil hj hlt).le
  · subst j
    exact le_rfl

theorem chartT_continuous (P : ChartParams) (hL : 0 < P.L0) :
    Continuous (chartT P) :=
  continuous_norm.div (continuous_norm.add continuous_const) fun y =>
    (add_pos_of_nonneg_of_pos (norm_nonneg y) hL).ne'

theorem chartT_in_unit (P : ChartParams) (hL : 0 < P.L0) (y : Space) :
    chartT P y ∈ Ico 0 1 := by
  have h := add_pos_of_nonneg_of_pos (norm_nonneg y) hL
  exact ⟨div_nonneg (norm_nonneg y) h.le, (div_lt_one h).mpr (lt_add_of_pos_right _ hL)⟩

theorem coord2_continuous : Continuous (fun y : Space => y 2) :=
  (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous

theorem height_abs_le (y : Space) : |heightRatio y| ≤ 1 := by
  by_cases hy : y = 0
  · simp [hy, heightRatio]
  have h := norm_pos_iff.mpr hy
  have hc : |y 2| ≤ ‖y‖ := by simpa using PiLp.norm_apply_le y (2 : Fin 3)
  rw [heightRatio, abs_div, abs_of_pos h]
  exact (div_le_one h).mpr hc

/-- Both spline halves have the same constant paper value on an open radial core. -/
theorem scalarEval_eventually_const {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    (hS : IsJoinedScalar 2 S) {tStar : ℝ} (hc : IsConstantCore tStar S) (hd : S.decay = 0) :
    ∃ a : ℝ, S.eval P =ᶠ[𝓝 (0 : Space)] fun _ => a := by
  obtain ⟨hpos, htStar, a, hcore⟩ := hc
  refine ⟨a.re, ?_⟩
  have hev : ∀ᶠ y in 𝓝 (0 : Space), chartT P y < tStar := by
    have h := (chartT_continuous P hL).continuousAt (x := (0 : Space))
    have hz : chartT P 0 = 0 := by simp [chartT]
    rw [ContinuousAt, hz] at h
    exact h.eventually (gt_mem_nhds hpos)
  filter_upwards [hev] with y hy
  have ht := chartT_in_unit P hL y
  obtain ⟨hit, hbt⟩ := cellIndex_closedInterval hS.upper.mesh.t_sorted
    hS.upper.mesh.t_first hS.upper.mesh.t_last ⟨ht.1, ht.2.le⟩
  obtain ⟨hup, hlo⟩ := hcore _ hit (next_le_knot hS.upper.mesh.t_sorted hit htStar hbt.1 hy)
  have hx := height_abs_le y
  simp only [ChartScalar.eval, hd, pow_zero, one_mul]
  split_ifs with sign
  · have hheight : heightRatio y ∈ Icc 0 1 :=
      ⟨div_nonneg sign (norm_nonneg _), (le_abs_self _).trans hx⟩
    have hb := cellIndex_closedInterval hS.upper.mesh.x_sorted hS.upper.mesh.x_first
      hS.upper.mesh.x_last hheight
    rw [Spline.evalHalf, hup _ hb.1, MvPolynomial.eval_C]
  · have hheight : -heightRatio y ∈ Icc 0 1 := by
      refine ⟨?_, (neg_le_abs _).trans hx⟩
      rw [heightRatio, ← neg_div]
      exact div_nonneg (neg_nonneg.mpr (le_of_not_ge sign)) (norm_nonneg _)
    have hb := cellIndex_closedInterval hS.lower.mesh.x_sorted hS.lower.mesh.x_first
      hS.lower.mesh.x_last hheight
    rw [Spline.evalHalf, ← hS.same_t, hlo _ hb.1, MvPolynomial.eval_C]

theorem scalarEval_core_derivatives {P : ChartParams} (hL : 0 < P.L0) {S : ChartScalar}
    (hS : IsJoinedScalar 2 S) {tStar : ℝ} (hc : IsConstantCore tStar S) (hd : S.decay = 0) :
    fderiv ℝ (S.eval P) 0 = 0 ∧ iteratedFDeriv ℝ 2 (S.eval P) 0 = 0 := by
  obtain ⟨a, ha⟩ := scalarEval_eventually_const hL hS hc hd
  constructor
  · rw [ha.fderiv_eq]
    exact fderiv_const_apply a
  · rw [(ha.iteratedFDeriv ℝ 2).eq_of_nhds]
    rw [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
    rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
