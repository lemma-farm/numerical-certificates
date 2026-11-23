import Translation.OffsetEnclosure

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open MeasureTheory Breakdown
noncomputable section

private theorem exterior_indicator_integral (r : ℝ) (F : Space → Space) :
    (∫⁻ y, ENNReal.ofReal (if r < ‖y‖ then ‖F y‖ ^ 2 else 0)) =
      ∫⁻ y in {y : Space | r < ‖y‖}, ENNReal.ofReal (‖F y‖ ^ 2) := by
  let S : Set Space := {y | r < ‖y‖}
  have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_norm.measurable
  rw [← lintegral_indicator hs]
  apply lintegral_congr
  intro y
  by_cases hy : r < ‖y‖ <;> simp [S, hy]

/-- Transfer the exterior check for an evaluated field to one with the same
norm almost everywhere on the tested exterior. -/
theorem TailChecks.exterior_energy_of_ae {ι : Type*} {S : Set ι} {r bound : ℝ}
    {f : ι → ℝ → Space → Space} (h : TailChecks S r bound f) (hr : 0 < r)
    {i : ι} (hi : i ∈ S) (F : ℝ → Space → Space)
    (agree : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1), ∀ᵐ y ∂volume.restrict {y : Space | r < ‖y‖},
      ‖F t y‖ = ‖f i t y‖) :
    periodLIntegral (fun t y => if r < ‖y‖ then ‖F t y‖ ^ 2 else 0) ≤ ENNReal.ofReal (bound^2) := by
  have same : periodLIntegral (fun t y => if r < ‖y‖ then ‖F t y‖ ^ 2 else 0) =
      periodLIntegral (fun t y => if r < ‖y‖ then ‖f i t y‖ ^ 2 else 0) := by
    unfold periodLIntegral
    apply lintegral_congr_ae
    filter_upwards [agree] with t exactAt
    rw [exterior_indicator_integral, exterior_indicator_integral]
    exact lintegral_congr_ae (exactAt.mono fun _ hy => congrArg (fun a : ℝ => ENNReal.ofReal (a ^ 2)) hy)
  rw [same]
  exact h.exterior_energy hr hi

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
