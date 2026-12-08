import Auxiliary.RadialBudget
import Claims

namespace AlpogeBuckmaster.Translation.Nontriviality
open Breakdown Breakdown.CertCell ShiftEnclosure MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section

private theorem norm_unit (i : Fin 3) : ‖unitVector i‖ = 1 := by
  simp [unitVector]

private theorem ae_differentiable_of_local_secants (f : Space → Space) {step U : ℝ}
    (hstep : 0 < step) (hU : 0 ≤ U)
    (test : ∀ y h : Space, ‖h‖ ≤ step → ‖f (y+h)-f y‖ ≤ U * ‖h‖) :
    ∀ᵐ y ∂volume, DifferentiableAt ℝ f y := by
  let B (z : Space) := Metric.ball z (step / 2)
  have openB (z) : IsOpen (B z) := Metric.isOpen_ball
  have cover : ⋃ z, B z = univ := by
    refine eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y, ?_⟩
    exact Metric.mem_ball_self (half_pos hstep)
  obtain ⟨T, hT, hcover⟩ := TopologicalSpace.isOpen_iUnion_countable B openB
  let _ : Countable T := hT.to_subtype
  have hcover' : ⋃ z : T, B z = univ := by rwa [iUnion_subtype, hcover]
  rw [← (Measure.restrict_univ (μ := (volume : Measure Space))), ← hcover']
  apply (ae_restrict_iUnion_iff _ _).2
  intro z
  have hlip : LipschitzOnWith ⟨U, hU⟩ f (B z) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro x hx y hy
    have hxy : ‖x-y‖ ≤ step := by
      rw [← dist_eq_norm]
      have hx' : dist x z < step / 2 := hx
      have hy' : dist y z < step / 2 := hy
      have hh := dist_triangle_right x y (z : Space)
      linarith
    change dist (f x) (f y) ≤ U * dist x y
    simpa [dist_eq_norm, add_comm y] using test y (x-y) hxy
  rw [ae_restrict_iff' (openB z).measurableSet]
  filter_upwards [hlip.ae_differentiableWithinAt_of_mem (μ := (volume : Measure Space))]
    with y hd hy
  exact (hd hy).differentiableAt ((openB z).mem_nhds hy)

/-- One tested direction suffices for a lower bound on the whole Jacobian.
Existence of the Fréchet derivative is used only almost everywhere. -/
private theorem jacobian_lower (f : Space → Space) (y : Space) {step L : ℝ}
    (hstep : 0 < step) (hL : 0 ≤ L) (hd : DifferentiableAt ℝ f y)
    (test : ∀ t : ℝ, |t| ≤ step →
      L * |t| ≤ ‖f (y+t • unitVector 0)-f y‖) :
    L ^ 2 ≤ matSq (fderiv ℝ f y) := by
  have limit := (hd.hasFDerivAt.hasLineDerivAt (unitVector 0)).tendsto_slope_zero_right.norm
  have directional : L ≤ ‖fderiv ℝ f y (unitVector 0)‖ := by
    apply ge_of_tendsto limit
    have close : Set.Iio step ∈ 𝓝[>] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hstep)
    filter_upwards [self_mem_nhdsWithin, close] with t (ht : 0 < t) (hclose : t < step)
    have h := test t (by rw [abs_of_pos ht]; exact hclose.le)
    rw [abs_of_pos ht] at h
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), ← div_eq_inv_mul]
    exact (le_div_iff₀ ht).2 h
  refine (pow_le_pow_left₀ hL directional 2).trans ?_
  unfold matSq
  exact Finset.single_le_sum (f := fun i => ‖fderiv ℝ f y (unitVector i)‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))

def cap (U : ℝ) (y : Space) : ℝ := U / (1+‖y‖^2)

theorem cap_nonneg {U : ℝ} (hU : 0 ≤ U) (y : Space) : 0 ≤ cap U y :=
  div_nonneg hU (by positivity)

private theorem cap_le {U : ℝ} (hU : 0 ≤ U) (y : Space) : cap U y ≤ U := by
  exact div_le_self hU (by linarith only [sq_nonneg ‖y‖])

theorem jacobian_finite (f : ℝ → Space → Space) {step U : ℝ}
    (hstep : 0 < step) (hU : 0 ≤ U)
    (upper : ∀ σ y h, ‖h‖ ≤ step → ‖f σ (y+h)-f σ y‖ ≤ cap U y * ‖h‖) :
    periodLIntegral (fun σ y => matSq (fderiv ℝ (f σ) y)) < ⊤ := by
  have fint : ∃ M : ℝ, (∫⁻ y : Space, ENNReal.ofReal (cap U y ^ 2)) ≤ ENNReal.ofReal M := by
    refine ⟨_, radialBudget 2 1 le_rfl (fun i => i) (fun _ => U) (by simp)
      (fun i _ => by push_cast; linarith) (by norm_num) (fun _ _ => hU) _ ?_ ?_⟩
    · intro i hi y _ _
      exact ⟨cap_nonneg hU y, (cap_le hU y).trans (le_max_left ..)⟩
    · intro y hy
      refine ⟨cap_nonneg hU y, ?_⟩
      change 1 < ‖y‖ at hy
      calc
        cap U y ≤ U / ‖y‖^2 := by
          apply div_le_div_of_nonneg_left hU (sq_pos_of_pos (zero_lt_one.trans hy))
          linarith
        _ = _ := by simp [div_eq_mul_inv]
  obtain ⟨M, hM⟩ := fint
  have slice (σ : ℝ) : (∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ (f σ) y))) ≤
      ENNReal.ofReal 3 * ENNReal.ofReal M := by
    have point (y : Space) : matSq (fderiv ℝ (f σ) y) ≤ 3 * cap U y ^ 2 := by
      have dh := NumericalCertificates.norm_fderiv_of_secants (f σ) y hstep (cap_nonneg hU y) (upper σ y)
      unfold matSq
      calc
        _ ≤ ∑ _ : Fin 3, cap U y ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          apply pow_le_pow_left₀ (norm_nonneg _) _ 2
          calc
            _ ≤ ‖fderiv ℝ (f σ) y‖ * ‖unitVector i‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ _ := by simpa [norm_unit] using dh
        _ = _ := by simp
    calc
      _ ≤ ∫⁻ y : Space, ENNReal.ofReal (3 * cap U y ^ 2) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (point y)
      _ ≤ _ := by
        simp_rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num)]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hM _
  refine lt_of_le_of_lt (lintegral_mono slice) ?_
  rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    ENNReal.ofReal_lt_top

theorem period_lower (f : ℝ → Space → Space) {step U L r a b : ℝ} (c : Space)
    (hstep : 0 < step) (hU : 0 ≤ U) (hL : 0 ≤ L) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (upper : ∀ σ y h, ‖h‖ ≤ step → ‖f σ (y+h)-f σ y‖ ≤ cap U y * ‖h‖)
    (lower : ∀ σ ∈ Ioo a b, ∀ y ∈ Metric.ball c r, ∀ t : ℝ, |t| ≤ step →
      L * |t| ≤ ‖f σ (y+t • unitVector 0)-f σ y‖) :
    4 * Real.pi * r^3 * (b-a) * L^2 / 3 ≤
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (f σ) y))).toReal := by
  have hfin := jacobian_finite f hstep hU upper
  have mass : 0 ≤ 4 * Real.pi * r^3 / 3 := by positivity
  have htime := (sub_pos.mpr hab).le
  have hcoef : 0 ≤ 4 * Real.pi * r^3 * (b-a) * L^2 / 3 := by positivity
  rw [← ENNReal.toReal_ofReal hcoef]
  apply ENNReal.toReal_mono hfin.ne
  have slice (σ : ℝ) (hσ : σ ∈ Ioo a b) :
      ENNReal.ofReal (L^2) * ENNReal.ofReal (4 * Real.pi * r^3 / 3) ≤
        ∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ (f σ) y)) := by
    have hdiff : ∀ᵐ y ∂volume, DifferentiableAt ℝ (f σ) y :=
      ae_differentiable_of_local_secants (f σ) hstep hU fun y h hh =>
        (upper σ y h hh).trans (mul_le_mul_of_nonneg_right (cap_le hU y) (norm_nonneg _))
    have bv : (volume : Measure Space) (Metric.ball c r) =
        ENNReal.ofReal (4 * Real.pi * r^3 / 3) := by
      rw [EuclideanSpace.volume_ball_fin_three, ← ENNReal.ofReal_pow hr.le,
        ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
      congr 1
      ring
    calc
      _ = ∫⁻ _ in Metric.ball c r, ENNReal.ofReal (L^2) := by
        rw [lintegral_const, Measure.restrict_apply_univ, bv]
      _ ≤ ∫⁻ y in Metric.ball c r, ENNReal.ofReal (matSq (fderiv ℝ (f σ) y)) := by
        apply setLIntegral_mono_ae' Metric.isOpen_ball.measurableSet
        filter_upwards [hdiff] with y hd hy
        exact ENNReal.ofReal_le_ofReal (jacobian_lower (f σ) y hstep hL hd (lower σ hσ y hy))
      _ ≤ _ := setLIntegral_le_lintegral _ _
  calc
    _ = ∫⁻ _ in Ioo a b, ENNReal.ofReal (L^2) * ENNReal.ofReal (4 * Real.pi * r^3 / 3) := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) mass)]
      congr 1
      ring
    _ ≤ ∫⁻ σ in Ioo a b, ∫⁻ y, ENNReal.ofReal (matSq (fderiv ℝ (f σ) y)) :=
      setLIntegral_mono' measurableSet_Ioo slice
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc ha hb)) le_rfl) le_rfl

end
end AlpogeBuckmaster.Translation.Nontriviality
