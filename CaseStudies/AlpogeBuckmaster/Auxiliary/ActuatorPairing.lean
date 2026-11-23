import PaperDefinitions

namespace AlpogeBuckmaster.Translation.OffsetEnclosure

open Breakdown Breakdown.CellReduction.Instantiation MeasureTheory

/-- A pairing supported in the closed ball agrees with its integral over the full period. -/
theorem periodPairing_eq_ballPairing_of_support {F M : ℝ → Space → Space} {r : ℝ}
    (outside : ∀ σ y, r < ‖y‖ → inner ℝ (F σ y) (M σ y) = 0) :
    periodPairing F M = ballPairing r F M := by
  unfold periodPairing ballPairing
  apply setIntegral_congr_fun measurableSet_Icc
  intro σ _
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  apply outside σ y
  simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hy

theorem periodPairing_eq_ballPairing_of_left {F M : ℝ → Space → Space} {r : ℝ}
    (outside : ∀ σ y, r < ‖y‖ → F σ y = 0) :
    periodPairing F M = ballPairing r F M :=
  periodPairing_eq_ballPairing_of_support (fun σ y hy => by simp [outside σ y hy])

theorem periodPairing_eq_ballPairing_of_right {F M : ℝ → Space → Space} {r : ℝ}
    (outside : ∀ σ y, r < ‖y‖ → M σ y = 0) :
    periodPairing F M = ballPairing r F M :=
  periodPairing_eq_ballPairing_of_support (fun σ y hy => by simp [outside σ y hy])

end AlpogeBuckmaster.Translation.OffsetEnclosure
