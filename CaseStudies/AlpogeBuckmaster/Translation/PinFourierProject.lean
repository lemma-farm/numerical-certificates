import Translation.FourierReference
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace AlpogeBuckmaster.Translation.PinFourier
open Breakdown Breakdown.CoerciveWeak FourierReference MeasureTheory
noncomputable section

abbrev cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_neg (s : ℝ) : cis (-s) = starRingEnd ℂ (cis s) := by
  simp [cis, ← Complex.exp_conj, Complex.conj_I, Complex.ofReal_neg]

theorem wave_split (ξ : Harmonic) (τ φ : ℝ) :
    wave ξ τ φ = cis (2 * Real.pi * (ξ.1 : ℝ) * τ) * cis ((ξ.2 : ℝ) * φ) :=
  cis_add _ _

theorem wave_add (ξ η : Harmonic) (τ φ : ℝ) :
    wave (ξ + η) τ φ = wave ξ τ φ * wave η τ φ := by
  have e : 2 * Real.pi * ((ξ + η).1 : ℝ) * τ + ((ξ + η).2 : ℝ) * φ =
      (2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ) +
      (2 * Real.pi * (η.1 : ℝ) * τ + (η.2 : ℝ) * φ) := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring
  exact (congrArg cis e).trans (cis_add _ _)

theorem wave_neg (ξ : Harmonic) (τ φ : ℝ) :
    wave (-ξ) τ φ = starRingEnd ℂ (wave ξ τ φ) := by
  have e : 2 * Real.pi * ((-ξ).1 : ℝ) * τ + ((-ξ).2 : ℝ) * φ =
      -(2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ) := by
    simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
    ring
  exact (congrArg cis e).trans (cis_neg _)

private theorem integral_cis_mul (b c : ℝ) (h : cis (c * b) = 1) :
    (∫ x in (0 : ℝ)..b, cis (c * x)) = if c = 0 then (b : ℂ) else 0 := by
  by_cases hc : c = 0
  · simp [hc, cis, intervalIntegral.integral_const]
  · have hc' : (c : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hc) Complex.I_ne_zero
    have exp (x : ℝ) : cis (c * x) = Complex.exp (((c : ℂ) * Complex.I) * x) := by
      rw [show cis (c * x) = Complex.exp (((c : ℂ) * x) * Complex.I) by simp [cis]]
      ring_nf
    simp_rw [exp]
    rw [integral_exp_mul_complex hc', ← exp b, h]
    simp [hc]

private theorem integral_azimuth (n : ℤ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), cis ((n : ℝ) * φ)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_cis_mul _ _]
  · simp
  · simpa only [cis, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, mul_assoc] using
      Complex.exp_int_mul_two_pi_mul_I n

private theorem integral_temporal (n : ℤ) :
    (∫ τ in (0 : ℝ)..1, cis (2 * Real.pi * (n : ℝ) * τ)) = if n = 0 then (1 : ℂ) else 0 := by
  rw [integral_cis_mul _ _]
  · simp [Real.pi_ne_zero]
  · rw [mul_one, mul_comm (2 * Real.pi) (n : ℝ)]
    simpa only [cis, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat, mul_assoc] using
      Complex.exp_int_mul_two_pi_mul_I n

private theorem waveInner (η : Harmonic) (c : ℂ) (τ : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), wave η τ φ * c) =
      cis (2 * Real.pi * (η.1 : ℝ) * τ) * ((if η.2 = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0) * c) := by
  simp_rw [wave_split, mul_assoc]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, integral_azimuth]

private theorem waveFull (η : Harmonic) (c : ℂ) :
    (1 / (2 * Real.pi) : ℂ) * (∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), wave η τ φ * c) =
      if η = 0 then c else 0 := by
  simp_rw [waveInner]
  rw [intervalIntegral.integral_mul_const, integral_temporal]
  by_cases h₁ : η.1 = 0 <;> by_cases h₂ : η.2 = 0
  · have all : η = 0 := Prod.ext h₁ h₂
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp [all, mul_assoc, hp]
  · have no : η ≠ 0 := fun e => h₂ (congrArg Prod.snd e)
    simp [h₁, h₂, no]
  · have no : η ≠ 0 := fun e => h₁ (congrArg Prod.fst e)
    simp [h₁, h₂, no]
  · have no : η ≠ 0 := fun e => h₁ (congrArg Prod.fst e)
    simp [h₁, h₂, no]

private theorem weightedReal (ξ η : Harmonic) (c : ℂ) (τ φ : ℝ) :
    wave (-ξ) τ φ * ((wave η τ φ * c).re : ℂ) =
      wave (η - ξ) τ φ * (c / 2) + wave (-η - ξ) τ φ * (starRingEnd ℂ c / 2) := by
  have real (z : ℂ) : (z.re : ℂ) = (z + starRingEnd ℂ z) / 2 := by
    rw [Complex.add_conj]
    push_cast
    ring
  rw [real, map_mul, ← wave_neg, sub_eq_add_neg, sub_eq_add_neg, wave_add, wave_add]
  ring

private theorem continuous_cis : Continuous cis :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private theorem continuous_wave_inner (η : Harmonic) (c : ℂ) :
    Continuous (fun τ => ∫ φ in (0 : ℝ)..(2 * Real.pi), wave η τ φ * c) := by
  simp_rw [waveInner]
  exact (continuous_cis.comp (continuous_const.mul continuous_id)).mul continuous_const

private theorem continuous_wave_term (η : Harmonic) (c : ℂ) (τ : ℝ) :
    Continuous (fun φ => wave η τ φ * c) := by
  simp_rw [wave_split]
  exact (continuous_const.mul (continuous_cis.comp (continuous_const.mul continuous_id))).mul continuous_const

/-- Orthogonality for finite real Fourier sums in the paper's normalization. -/
theorem projectsWaves : ProjectsWaves := by
  intro α β s ν w f b hf ξ
  let g (a : α) (τ φ : ℝ) := wave (ν a - ξ) τ φ * (w a / 2) +
    wave (-ν a - ξ) τ φ * (starRingEnd ℂ (w a) / 2)
  have term (a : α) (τ : ℝ) : IntervalIntegrable (fun φ => g a τ φ) volume 0 (2 * Real.pi) :=
    ((continuous_wave_term _ _ _).add (continuous_wave_term _ _ _)).intervalIntegrable ..
  have inner (τ : ℝ) : (∫ φ in (0 : ℝ)..(2 * Real.pi), ∑ a ∈ s, g a τ φ) =
      ∑ a ∈ s, ∫ φ in (0 : ℝ)..(2 * Real.pi), g a τ φ :=
    intervalIntegral.integral_finsetSum (fun a _ => term a τ)
  have split (a : α) (τ : ℝ) : (∫ φ in (0 : ℝ)..(2 * Real.pi), g a τ φ) =
      (∫ φ in (0 : ℝ)..(2 * Real.pi), wave (ν a - ξ) τ φ * (w a / 2)) +
      (∫ φ in (0 : ℝ)..(2 * Real.pi), wave (-ν a - ξ) τ φ * (starRingEnd ℂ (w a) / 2)) :=
    intervalIntegral.integral_add ((continuous_wave_term _ _ _).intervalIntegrable ..)
      ((continuous_wave_term _ _ _).intervalIntegrable ..)
  have outer (a : α) : Continuous (fun τ => ∫ φ in (0 : ℝ)..(2 * Real.pi), g a τ φ) := by
    simp_rw [split]
    exact (continuous_wave_inner _ _).add (continuous_wave_inner _ _)
  have eval (τ φ : ℝ) :
      Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) *
        (f τ φ b : ℂ) = ∑ a ∈ s, g a τ φ := by
    rw [show Complex.exp (-(((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)) =
        wave (-ξ) τ φ by
          congr 1
          simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg, Complex.ofReal_add, Complex.ofReal_mul,
            Complex.ofReal_neg]
          ring,
      hf, Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => weightedReal ξ (ν a) (w a) τ φ
  unfold modeAverage
  simp_rw [eval, inner]
  rw [intervalIntegral.integral_finsetSum (fun a _ => (outer a).intervalIntegrable ..), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp_rw [split]
  rw [intervalIntegral.integral_add ((continuous_wave_inner _ _).intervalIntegrable ..)
    ((continuous_wave_inner _ _).intervalIntegrable ..), mul_add, waveFull, waveFull]
  simp [sub_eq_zero, eq_comm]

end
end AlpogeBuckmaster.Translation.PinFourier
