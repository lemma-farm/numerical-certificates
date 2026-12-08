import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import NumericalCertificates.Auxiliary
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open MeasureTheory Set
noncomputable section

abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- One bounded shell in the shift budget. A linear interpolation of its
endpoint bounds is at most their maximum throughout the shell. -/
theorem shellBudget (p : ℕ) {lo hi a b : ℝ} (hlo : 0 ≤ lo) (hord : lo ≤ hi)
    (ha : 0 ≤ a) (g : Space3 → ℝ)
    (test : ∀ x, lo < ‖x‖ → ‖x‖ ≤ hi → 0 ≤ g x ∧ g x ≤ max a b) :
    let S := Metric.closedBall (0 : Space3) hi \ Metric.closedBall 0 lo
    (∫⁻ x in S, ENNReal.ofReal (g x ^ p)) ≤
      ENNReal.ofReal (4 * Real.pi * (hi^3-lo^3) * (max a b)^p / 3) := by
  intro S
  have ball (r : ℝ) (hr : 0 ≤ r) :
      (volume : Measure Space3).real (Metric.closedBall 0 r) = r^3 * (Real.pi*4/3) := by
    simp [Measure.real, EuclideanSpace.volume_closedBall_fin_three, hr,
      show 0 ≤ Real.pi * 4 / 3 by positivity]
  have vol : volume.real S = (hi^3-lo^3)*(Real.pi*4/3) := by
    rw [show S = _ from rfl, measureReal_sdiff (Metric.closedBall_subset_closedBall hord)
      Metric.isClosed_closedBall.measurableSet measure_closedBall_lt_top.ne, ball _ (hlo.trans hord), ball _ hlo]
    ring
  have hfin : volume S ≠ ⊤ := (lt_of_le_of_lt (measure_mono sdiff_subset) measure_closedBall_lt_top).ne
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal ((max a b)^p) := by
      apply setLIntegral_mono' (Metric.isClosed_closedBall.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
      intro x hx
      have hh := test x (by simpa [Metric.mem_closedBall] using hx.2) (by simpa [Metric.mem_closedBall] using hx.1)
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hh.1 hh.2 p)
    _ = _ := by
      rw [lintegral_const, Measure.restrict_apply_univ, ← ofReal_measureReal hfin, vol,
        ← ENNReal.ofReal_mul (pow_nonneg (ha.trans (le_max_left a b)) _)]
      congr 1
      ring

/-- Exact radial moment of the inverse-square continuation from the last knot.
The Jacobian contributes r²; multiplication by 4π gives its spatial budget. -/
theorem exteriorMoment (p : ℕ) (hp : 2 ≤ p) (R b : ℝ) (hR : 0 < R) :
    IntegrableOn (fun r : ℝ => r^2 * (b * (R/r)^2)^p) (Ioi R) ∧
    (∫ r in Ioi R, r^2 * (b * (R/r)^2)^p) = b^p * R^3 / (2*p-3 : ℕ) := by
  let a : ℝ := 2 - (2*p : ℕ)
  let C := b^p * R^(2*p)
  have ha : a < -1 := by dsimp [a]; push_cast; exact_mod_cast (show (2 : ℤ) - 2*(p : ℤ) < -1 by omega)
  have term (r : ℝ) (hr : r ∈ Ioi R) : C * r^a = r^2 * (b * (R/r)^2)^p := by
    change b^p * R^(2*p) * r^((2:ℝ)-(2*p : ℕ)) = _
    rw [Real.rpow_sub (hR.trans hr), Real.rpow_natCast, Real.rpow_two]
    simp only [mul_pow, div_pow, ← pow_mul]
    ring
  constructor
  · have h : IntegrableOn (fun r : ℝ => C * r^a) (Ioi R) := (integrableOn_Ioi_rpow_of_lt ha hR).const_mul C
    exact h.congr_fun term measurableSet_Ioi
  · rw [← setIntegral_congr_fun measurableSet_Ioi term, integral_const_mul, integral_Ioi_rpow_of_lt ha hR]
    have he : a + 1 = (3:ℝ) - (2*p : ℕ) := by dsimp [a]; ring
    rw [he, Real.rpow_sub hR, Real.rpow_natCast, Real.rpow_ofNat]
    have hp3 : 3 ≤ 2*p := by omega
    rw [Nat.cast_sub hp3]
    dsimp [C]
    rw [show (3:ℝ) - (2*p : ℕ) = -((2*p : ℕ) - (3:ℝ)) by ring, neg_div_neg_eq]
    field_simp

/-- A pointwise enclosure outside the last sphere gives the finite exterior
charge used for the squared centre gradient and cubed box gradient. -/
theorem exteriorBudget (p : ℕ) (hp : 2 ≤ p) (R b : ℝ) (hR : 0 < R) (hb : 0 ≤ b)
    (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (test : ∀ x, R < ‖x‖ → 0 ≤ g x ∧ g x ≤ b * (R / ‖x‖)^2) :
    (∫⁻ x in {x | R < ‖x‖}, ENNReal.ofReal (g x ^ p)) ≤
      ENNReal.ofReal (4 * Real.pi * (b^p * R^3 / (2*p-3 : ℕ))) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let tail := (Ioi R).indicator (fun r : ℝ => (b * (R/r)^2)^p)
  let moment := fun r : ℝ => r^2 * (b * (R/r)^2)^p
  have hw : (fun r : ℝ => r^2 * tail r) = (Ioi R).indicator moment := by
    funext r
    by_cases h : r ∈ Ioi R <;> simp [tail, moment, h]
  obtain ⟨hint,hval⟩ := exteriorMoment p hp R b hR
  have fint : Integrable (fun x : E => tail ‖x‖) := by
    apply (integrable_fun_norm_addHaar volume).2
    simpa [E, smul_eq_mul, hw] using (integrable_indicator_iff measurableSet_Ioi).2 hint |>.integrableOn (s := Ioi 0)
  have hmoment : (∫ r in Ioi (0:ℝ), r^2 * tail r) = b^p * R^3 / (2*p-3 : ℕ) := by
    rw [show (∫ r in Ioi (0:ℝ), r^2 * tail r) = ∫ r in Ioi (0:ℝ), (Ioi R).indicator moment r from congrArg _ hw]
    rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.mpr (Ioi_subset_Ioi hR.le)]
    exact hval
  have vol : (volume : Measure E).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    simp [E, Measure.real, EuclideanSpace.volume_ball_fin_three, show 0 ≤ Real.pi * 4 / 3 by positivity]
  have total : (∫ x : E, tail ‖x‖) = 4 * Real.pi * (b^p * R^3 / (2*p-3 : ℕ)) := by
    rw [integral_fun_norm_addHaar volume]
    simp only [E, finrank_euclideanSpace_fin, Nat.reduceSub, smul_eq_mul, hmoment, vol, nsmul_eq_mul]
    ring
  have nn : ∀ x : E, 0 ≤ tail ‖x‖ := fun x => indicator_nonneg (fun _ _ => pow_nonneg (mul_nonneg hb (sq_nonneg _)) _) _
  rw [← total, ofReal_integral_eq_lintegral_ofReal fint (ae_of_all _ nn)]
  refine le_trans ?_ (setLIntegral_le_lintegral {x : E | R < ‖x‖} _)
  apply setLIntegral_mono' (measurableSet_lt measurable_const continuous_norm.measurable)
  intro x hx
  change R < ‖x‖ at hx
  have h := test x hx
  exact ENNReal.ofReal_le_ofReal (by simpa [tail, mem_Ioi.mpr hx] using pow_le_pow_left₀ h.1 h.2 p)

/-- Sum the shell bounds and the exterior continuation. Values of the knot
and height tables beyond index n never enter either side. -/
theorem radialBudget (p n : ℕ) (hp : 2 ≤ p) (r b : ℕ → ℝ)
    (h0 : r 0 = 0) (hr : ∀ i < n, r i ≤ r (i+1)) (hR : 0 < r n)
    (hb : ∀ i ≤ n, 0 ≤ b i) (g : Space3 → ℝ)
    (shell : ∀ i < n, ∀ x, r i < ‖x‖ → ‖x‖ ≤ r (i+1) →
      0 ≤ g x ∧ g x ≤ max (b i) (b (i+1)))
    (tail : ∀ x, r n < ‖x‖ → 0 ≤ g x ∧ g x ≤ b n * (r n / ‖x‖)^2) :
    (∫⁻ x, ENNReal.ofReal (g x ^ p)) ≤ ENNReal.ofReal
      ((∑ i ∈ Finset.range n, 4 * Real.pi * (r (i+1)^3-r i^3) *
        (max (b i) (b (i+1)))^p / 3) + 4 * Real.pi * (b n^p * r n^3 / (2*p-3 : ℕ))) := by
  let B := fun i => Metric.closedBall (0 : Space3) (r i)
  let f := fun x => ENNReal.ofReal (g x ^ p)
  let cost := fun i => 4 * Real.pi * (r (i+1)^3-r i^3) * (max (b i) (b (i+1)))^p / 3
  have positive (i) (hi : i ≤ n) : 0 ≤ r i := by
    induction i with
    | zero => simp [h0]
    | succ i ih => exact (ih (by omega)).trans (hr i (by omega))
  have hc (i) (hi : i < n) : 0 ≤ cost i := by
    have := sub_nonneg.mpr (pow_le_pow_left₀ (positive i hi.le) (hr i hi) 3)
    have := (hb i hi.le).trans (le_max_left (b i) (b (i+1)))
    dsimp [cost]
    positivity
  have ballBound (j) (hj : j ≤ n) :
      ∫⁻ x in B j, f x ≤ ENNReal.ofReal (∑ i ∈ Finset.range j, cost i) := by
    induction j with
    | zero => simp [B,h0]
    | succ j ih =>
      have h := shellBudget p (positive j (by omega)) (hr j (by omega)) (hb j (by omega)) g (shell j (by omega))
      have cover : B (j+1) = B j ∪ (B (j+1) \ B j) :=
        (union_sdiff_cancel (Metric.closedBall_subset_closedBall (hr j (by omega)))).symm
      rw [cover, Finset.sum_range_succ, ENNReal.ofReal_add
        (Finset.sum_nonneg fun i hi => hc i (by have := Finset.mem_range.mp hi; omega)) (hc j (by omega))]
      exact (lintegral_union_le f _ _).trans (add_le_add (ih (by omega)) h)
  let T : Set Space3 := {x | r n < ‖x‖}
  have cover : B n ∪ T = univ := by ext x; simp [B,T, Metric.mem_closedBall, le_or_gt]
  have ht := exteriorBudget p hp (r n) (b n) hR (hb n le_rfl) g tail
  have := positive n le_rfl
  have := hb n le_rfl
  rw [← setLIntegral_univ, ← cover, ENNReal.ofReal_add
    (Finset.sum_nonneg fun i hi => hc i (Finset.mem_range.mp hi)) (by positivity)]
  exact (lintegral_union_le f _ _).trans (add_le_add (ballBound n le_rfl) ht)


/-- The displacement used by the DSL's unrestricted seed. -/
def displacement (step : ℝ) (seed : Space3) : Space3 :=
  (step / max 1 ‖seed‖) • seed

theorem range_displacement {step : ℝ} (hs : 0 < step) :
    Set.range (displacement step) = Metric.closedBall 0 step := by
  ext h
  constructor
  · rintro ⟨z,rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, displacement, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hs.le (le_max_left 1 ‖z‖ |>.trans' zero_le_one))]
    have hd : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left ..)
    calc
      _ ≤ step / max 1 ‖z‖ * max 1 ‖z‖ :=
        mul_le_mul_of_nonneg_left (le_max_right ..) (div_nonneg hs.le hd.le)
      _ = step := div_mul_cancel₀ _ hd.ne'
  · intro hh
    rw [Metric.mem_closedBall, dist_zero_right] at hh
    refine ⟨step⁻¹ • h, ?_⟩
    have hz : ‖step⁻¹ • h‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
      simpa [div_eq_inv_mul] using (div_le_one hs).2 hh
    simp [displacement, max_eq_left hz, smul_smul, hs.ne']

/-- The shift checks use the same knots and heights in the secant tests and
in the finite budget. Specializing p to 2 or 3 bounds the gradient integral
of the centre or box difference at a fixed time and parameter. -/
theorem gradientBudgetOfSecants (p n : ℕ) (hp : 2 ≤ p) (r b : ℕ → ℝ)
    (h0 : r 0 = 0) (hr : ∀ i < n, r i < r (i+1)) (hR : 0 < r n)
    (hb : ∀ i ≤ n, 0 ≤ b i) (f : Space3 → Space3) {step : ℝ} (hs : 0 < step)
    (shell : ∀ i < n, ∀ x : Space3, r i < ‖x‖ → ‖x‖ ≤ r (i+1) →
      ∀ seed : Space3,
      let h := displacement step seed
      let t := (‖x‖-r i)/(r (i+1)-r i)
      ‖f (x+h)-f x‖ ≤ ((1-t)*b i + t*b (i+1))*‖h‖)
    (tail : ∀ x : Space3, r n < ‖x‖ → ∀ seed : Space3,
      let h := displacement step seed
      ‖f (x+h)-f x‖ ≤ (b n * (r n/‖x‖)^2)*‖h‖) :
    (∫⁻ x, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ p)) ≤ ENNReal.ofReal
      ((∑ i ∈ Finset.range n, 4 * Real.pi * (r (i+1)^3-r i^3) *
        (max (b i) (b (i+1)))^p / 3) + 4 * Real.pi * (b n^p * r n^3 / (2*p-3 : ℕ))) := by
  have covers (h : Space3) (hh : ‖h‖ ≤ step) : h ∈ Set.range (displacement step) := by
    rw [range_displacement hs, Metric.mem_closedBall, dist_zero_right]
    exact hh
  apply radialBudget p n hp r b h0 (fun i hi => (hr i hi).le) hR hb
  · intro i hi x hx hy
    refine ⟨norm_nonneg _, NumericalCertificates.norm_fderiv_of_secants f x hs
      ((hb i hi.le).trans (le_max_left _ _)) ?_⟩
    intro h hh
    let t := (‖x‖ - r i) / (r (i+1) - r i)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr (hr i hi).le)
    have hu : t ≤ 1 := (div_le_one (sub_pos.mpr (hr i hi))).2 (by linarith)
    have cap : (1-t)*b i + t*b (i+1) ≤ max (b i) (b (i+1)) := by
      calc
        _ ≤ (1-t)*max (b i) (b (i+1)) + t*max (b i) (b (i+1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr hu))
            (mul_le_mul_of_nonneg_left (le_max_right ..) ht)
        _ = _ := by ring
    obtain ⟨seed,rfl⟩ := covers h hh
    exact (shell i hi x hx hy seed).trans (mul_le_mul_of_nonneg_right cap (norm_nonneg _))
  · intro x hx
    refine ⟨norm_nonneg _, NumericalCertificates.norm_fderiv_of_secants f x hs
      (mul_nonneg (hb n le_rfl) (sq_nonneg _)) ?_⟩
    intro h hh
    obtain ⟨seed,rfl⟩ := covers h hh
    exact tail x hx seed

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
