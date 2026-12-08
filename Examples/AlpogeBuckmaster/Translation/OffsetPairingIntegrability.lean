import Translation.OffsetEnclosure
import Mathlib.MeasureTheory.Integral.Prod

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates MeasureTheory Breakdown
open ShiftEnclosure (vectorTensor)
open private inner_coord from Translation.DefectFieldsCoordinates
noncomputable section

/-- A finite polynomial enclosure on a time interval and a ball provides a
uniform bound there. Measurability then supplies both integrals in the
paper's ball pairing. -/
theorem pairing_integrability (c : Tensor (CellIntegral.Coeff n)) (err radius : ℝ)
    (f : ℝ × Space → ℝ) (meas : Measurable f)
    (approx : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (0 : Space) radius,
      |f (t,y) - CellIntegral.poly c t| ≤ err) :
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, IntegrableOn (fun y => f (t,y)) (Metric.closedBall (0 : Space) radius)) ∧
    IntervalIntegrable (fun t => ∫ y in Metric.closedBall (0 : Space) radius, f (t,y)) volume 0 1 := by
  let U := Metric.closedBall (0 : Space) radius
  let C : ℝ := err + ∑ i, |c i|
  have bound (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (y : Space) (hy : y ∈ U) : ‖f (t,y)‖ ≤ C := by
    have polynomial : ‖CellIntegral.poly c t‖ ≤ ∑ i, |c i| := by
      unfold CellIntegral.poly
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht.1.le]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2.le)
    calc
      ‖f (t,y)‖ = ‖(f (t,y) - CellIntegral.poly c t) + CellIntegral.poly c t‖ := by rw [sub_add_cancel]
      _ ≤ ‖f (t,y)-CellIntegral.poly c t‖ + ‖CellIntegral.poly c t‖ := norm_add_le _ _
      _ ≤ C := add_le_add (approx t ht y hy) polynomial
  have finite : volume U < ⊤ := measure_closedBall_lt_top
  constructor
  · intro t ht
    apply Measure.integrableOn_of_bounded finite.ne
      (meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    exact (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun y hy => bound t ht y hy
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).2
    apply Measure.integrableOn_of_bounded (by simp)
      (meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict U)).aestronglyMeasurable
    apply (ae_restrict_mem measurableSet_Ioo).mono
    intro t ht
    exact norm_setIntegral_le_of_norm_le_const finite (bound t ht)

/-- A measurable pairing evaluator only needs the raw point and moment
residuals. Its two integrability obligations follow from those point tests. -/
def PairingChecks.of_measurable {n : ℕ} {r target bound : ℝ} {F M : ℝ → Space → Space}
    (c : Tensor (CellIntegral.Coeff n)) (e : ℝ)
    (meas : Measurable fun z : ℝ × Space => inner ℝ (F z.1 z.2) (M z.1 z.2))
    (points : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (0 : Space) r,
      ∀ ε > 0, 0 < pairingAt c t (vectorTensor (F t y)) (vectorTensor (M t y)) e ε)
    (cost : ∀ ε > 0, 0 < pairingCost c r target e bound ε) : PairingChecks n r target bound F M := by
  have integ := pairing_integrability c e r _ meas (by
    intro t ht y hy
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    simpa only [pairingAt_eval,inner_coord,vectorTensor,vecCoord,Fin.cases_zero] using points t ht y hy ε he)
  exact ⟨c,e,integ.1,integ.2,points,cost⟩

/-- Queries on exceptional knots and axes can be handled by almost-everywhere
agreement of the evaluated pairing with the paper pairing. -/
theorem pairing_bound_of_evaluator {n : ℕ} {r target error : ℝ} {F M f m : ℝ → Space → Space}
    (checks : PairingChecks n r target error f m) (hr : 0 ≤ r)
    (equal : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      ∀ᵐ y ∂volume.restrict (Metric.closedBall (0 : Space) r),
        inner ℝ (F t y) (M t y) = inner ℝ (f t y) (m t y)) :
    |CellReduction.Instantiation.ballPairing r F M - target| ≤ error := by
  have eq : CellReduction.Instantiation.ballPairing r F M = CellReduction.Instantiation.ballPairing r f m :=
    integral_congr_ae (equal.mono fun t ht => integral_congr_ae ht)
  rw [eq]
  exact checks.bound_pairing hr

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
