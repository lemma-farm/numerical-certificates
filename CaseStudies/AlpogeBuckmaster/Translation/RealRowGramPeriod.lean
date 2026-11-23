import Translation.RealRowGramFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown FourierReference PinFourier MeasureTheory
noncomputable section

theorem wave_periodic_angle (ξ : Harmonic) (σ : ℝ) :
    Function.Periodic (wave ξ σ) (2 * Real.pi) := by
  intro θ
  rw [wave_split, wave_split, mul_add, cis_add]
  have angle : cis ((ξ.2 : ℝ) * (2 * Real.pi)) = 1 := by
    have exponent :
        ((((ξ.2 : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
          (ξ.2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast
      ring
    simp only [cis, exponent, Complex.exp_int_mul_two_pi_mul_I]
  rw [angle, mul_one]

/-- The Cartesian polar chart uses the symmetric angular interval. Integer
azimuth frequencies give the same average on the paper's full period. -/
theorem torusAverage_eq_symmetric (ξ η : Harmonic) (u v : ℂ) :
    torusAverage ξ η u v =
      (1 / (2 * Real.pi)) * ∫ σ in Set.Icc (0 : ℝ) 1, ∫ θ in Set.Ioo (-Real.pi) Real.pi,
        (wave ξ σ θ * u).re * (wave η σ θ * v).re := by
  have angle (σ : ℝ) :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), (wave ξ σ θ * u).re * (wave η σ θ * v).re) =
        ∫ θ in Set.Ioo (-Real.pi) Real.pi, (wave ξ σ θ * u).re * (wave η σ θ * v).re := by
    have periodic : Function.Periodic (fun θ => (wave ξ σ θ * u).re * (wave η σ θ * v).re)
        (2 * Real.pi) := fun θ => by
      change (wave ξ σ (θ + 2 * Real.pi) * u).re * (wave η σ (θ + 2 * Real.pi) * v).re =
        (wave ξ σ θ * u).re * (wave η σ θ * v).re
      rw [wave_periodic_angle ξ σ θ, wave_periodic_angle η σ θ]
    have h := periodic.intervalIntegral_add_eq 0 (-Real.pi)
    have hx : -(Real.pi) + 2 * Real.pi = Real.pi := by ring
    rw [zero_add, hx, intervalIntegral.integral_of_le (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),
      integral_Ioc_eq_integral_Ioo] at h
    exact h
  unfold torusAverage
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  simp_rw [angle]

end
end AlpogeBuckmaster.Translation.RealRowGram
