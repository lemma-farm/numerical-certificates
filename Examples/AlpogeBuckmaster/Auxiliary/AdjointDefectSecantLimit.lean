import PaperDefinitions

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open Breakdown Breakdown.AdjointDefect MeasureTheory Filter
open scoped Topology
noncomputable section

def secant (F : Space → Space) (y : Space) (h : ℝ) (b : Fin 3) : Space :=
  h⁻¹ • (F (y+h • unitVector b)-F y)

/-- Secant tests recover the actual squared norm of the derivative error.
The baseline applies where the paper's totalized derivative is zero. -/
theorem matSq_fderiv_sub_le_of_secant_norms (G : Space →L[ℝ] Space) (F : Space → Space)
    (y : Space) (cap : ℝ)
    (pass : ∀ h ∈ Set.Ioo (0 : ℝ) 1, (∑ b, ‖G (unitVector b)-secant F y h b‖^2) ≤ cap)
    (baseline : ¬ DifferentiableAt ℝ F y → matSq G ≤ cap) :
    matSq (G-fderiv ℝ F y) ≤ cap := by
  by_cases hd : DifferentiableAt ℝ F y
  · have lim (i : Fin 3) :
        Tendsto (fun h => ‖G (unitVector i) - secant F y h i‖^2) (𝓝[>] (0 : ℝ))
          (𝓝 (‖G (unitVector i) - fderiv ℝ F y (unitVector i)‖^2)) := by
      have slope := (hd.hasFDerivAt.hasLineDerivAt (unitVector i)).tendsto_slope_zero_right
      exact (tendsto_const_nhds.sub slope).norm.pow 2
    unfold matSq
    simp only [sub_apply]
    let : NeBot (𝓝[>] (0 : ℝ)) := nhdsGT_neBot 0
    apply le_of_tendsto (tendsto_finsetSum Finset.univ fun i _ => lim i)
    have upper : Set.Iio (1 : ℝ) ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, upper] with h hl hu
    have hstep : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨hl, hu⟩
    exact pass h hstep
  · simpa only [fderiv_zero_of_not_differentiableAt hd, sub_zero] using baseline hd

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
