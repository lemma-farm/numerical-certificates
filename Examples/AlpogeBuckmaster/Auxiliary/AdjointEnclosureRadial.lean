import Auxiliary.RadialTables

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode ShiftEnclosure MeasureTheory
noncomputable section

/-- The shell mass and the analytic inverse-square exterior bound control
the integral of any field enclosed by the same radial table. -/
theorem radial_size_bound (m p : ℕ) (hp : 2 ≤ p) (knots heights : Tensor (Vec (m+2)))
    (f : Space3 → Space3) (bound : ℝ) (o : Coord [])
    (h0 : vectorEntry knots 0 = 0)
    (hr : ∀ i < m+1, vectorEntry knots i < vectorEntry knots (i+1))
    (hb : ∀ i ≤ m+1, 0 ≤ vectorEntry heights i)
    (pointwise : ∀ y, ‖f y‖ ≤ radialEnvelope (m+1) (vectorEntry knots) (vectorEntry heights) ‖y‖)
    (budget : (mass m p (.next .here) .here).eval (.cons heights (.cons knots .nil)) o ≤ bound^p) :
    (∫⁻ y, ENNReal.ofReal (‖f y‖^p)) ≤ ENNReal.ofReal (bound^p) := by
  let r := vectorEntry knots
  let b := vectorEntry heights
  have next_pos (i : ℕ) (hi : i ≤ m) : 0 < r (i+1) := by
    induction i with
    | zero => simpa only [h0] using hr 0 (Nat.zero_lt_succ m)
    | succ i ih => exact (ih (by omega)).trans (hr (i+1) (by omega))
  have hR := next_pos m le_rfl
  have shell (i : ℕ) (hi : i < m+1) (y : Space3) (hlo : r i < ‖y‖) (hhi : ‖y‖ ≤ r (i+1)) :
      0 ≤ ‖f y‖ ∧ ‖f y‖ ≤ max (b i) (b (i+1)) := by
    refine ⟨norm_nonneg _, (pointwise y).trans ?_⟩
    rw [radialEnvelope_shell hr hR hi hlo.le hhi]
    let t := (‖y‖-r i)/(r (i+1)-r i)
    change (1-t)*b i+t*b (i+1) ≤ _
    have hgap := sub_pos.mpr (hr i hi)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hlo.le) hgap.le
    have ht1 : t ≤ 1 := (div_le_one hgap).2 (sub_le_sub_right hhi _)
    calc
      _ ≤ (1-t)*max (b i) (b (i+1))+t*max (b i) (b (i+1)) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr ht1))
          (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)
      _ = _ := by ring
  have tail (y : Space3) (hy : r (m+1) < ‖y‖) :
      0 ≤ ‖f y‖ ∧ ‖f y‖ ≤ b (m+1) * (r (m+1)/‖y‖)^2 := by
    exact ⟨norm_nonneg _, by simpa only [radialEnvelope_exterior hr hy.le] using pointwise y⟩
  have integral := radialBudget p (m+1) hp r b h0 (fun i hi => (hr i hi).le) hR hb
    (fun y => ‖f y‖) shell tail
  have entry (v : Tensor (Vec (m+2))) (i : Fin (m+2)) : v (vecCoord i) = vectorEntry v i := by
    simp [vectorEntry, i.isLt]
  have eval := mass_eval m p hp (.next .here) .here (.cons heights (.cons knots .nil)) r b
    (entry knots) (entry heights) o
  exact integral.trans (ENNReal.ofReal_le_ofReal (eval ▸ budget))

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
