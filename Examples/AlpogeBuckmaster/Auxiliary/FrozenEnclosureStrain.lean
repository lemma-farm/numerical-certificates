import Auxiliary.RadialBudget
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

namespace AlpogeBuckmaster.Translation.FrozenEnclosure
open Filter ShiftEnclosure
open scoped Topology

/-- A lower bound on the directional secants over the displacement ball gives
the same lower bound on the quadratic form of the spatial derivative. -/
theorem strain_lower_of_displacement (f : Space3 → Space3) (y : Space3) {step a : ℝ}
    (hs : 0 < step) (ha : 0 ≤ a)
    (test : ∀ seed : Space3, let h := displacement step seed
      0 ≤ inner ℝ (f (y + h) - f y) h + a * ‖h‖ ^ 2) (u : Space3) :
    -a * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ f y u) u := by
  by_cases hd : DifferentiableAt ℝ f y
  · have limit := (hd.hasFDerivAt.hasLineDerivAt u).tendsto_slope_zero_right.inner (𝕜 := ℝ)
      (tendsto_const_nhds (x := u))
    apply ge_of_tendsto limit
    have hcont : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    have hstep : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 (0 : Space3)) := by
      simpa only [zero_smul] using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hstep.eventually (Metric.closedBall_mem_nhds 0 hs)]
      with t (ht : 0 < t) htu
    have hmem : t • u ∈ Set.range (displacement step) := range_displacement hs ▸ htu
    obtain ⟨seed, hseed⟩ := hmem
    have htest := test seed
    dsimp only at htest
    rw [hseed, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at htest
    rw [real_inner_smul_left, ← mul_le_mul_iff_of_pos_left ht, mul_inv_cancel_left₀ ht.ne']
    apply (mul_le_mul_iff_of_pos_left ht).mp
    nlinarith only [htest]
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply, inner_zero_left, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg ha (sq_nonneg ‖u‖))

end AlpogeBuckmaster.Translation.FrozenEnclosure
