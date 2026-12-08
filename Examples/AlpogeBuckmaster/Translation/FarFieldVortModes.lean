import Translation.FarFieldVort

namespace AlpogeBuckmaster.Translation.FarFieldVort

open Breakdown Breakdown.CertCell Breakdown.CertCell.CellCalculus Breakdown.CoerciveWeak
open MeasureTheory
open private vortGradMap_coord from Translation.FarFieldVort
open private sum_coord clm_coord from Translation.DefectFieldsCoordinates

noncomputable section

private theorem vortGradMap_eq_curlVec (H : Space →L[ℝ] Space →L[ℝ] Space) (u : Space) :
    vortGradMap H u = curlVec (H u) := by
  ext i
  have curl_coord : curlVec (H u) i =
      ∑ a : Fin 3, ∑ b : Fin 3, alternatingSymbol i a b * H u (unitVector a) b := by
    simp [curlVec, sum_coord, PiLp.smul_apply, smul_eq_mul, unitVector, PiLp.single_apply, mul_ite]
  rw [vortGradMap_coord, curl_coord]
  have h (a b : Fin 3) :
      H u (unitVector a) b = ∑ j, H (unitVector j) (unitVector a) b * u j :=
    clm_coord (H.flip (unitVector a)) u b
  simp only [vortGrad, h, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem curl_rotation (G : Space →L[ℝ] Space) (θ : ℝ) (i : Fin 3) :
    axialRot (-θ) (curlVec G) i =
      ∑ j : Fin 3, ∑ m : Fin 3, alternatingSymbol i j m *
        axialRot (-θ) (G (axialRot θ (unitVector j))) m := by
  fin_cases i <;>
    norm_num [axialRot, curlVec, Fin.sum_univ_three, alternatingSymbol, unitVector,
      map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Real.sin_neg, Real.cos_neg]
  · ring
  · ring
  · linear_combination
      ((G (EuclideanSpace.single 1 1)) 0 - (G (EuclideanSpace.single 0 1)) 1) * Real.sin_sq_add_cos_sq θ

/-- Curling the Hessian in the co-rotating Cartesian frame gives the
co-rotating vorticity gradient, for every direction of differentiation. -/
theorem rotatedVortGrad_coord (H : Space →L[ℝ] Space →L[ℝ] Space) (θ : ℝ) (u : Space) (i : Fin 3) :
    axialRot (-θ) (vortGradMap H u) i =
      ∑ j : Fin 3, ∑ m : Fin 3, alternatingSymbol i j m *
        axialRot (-θ) (H u (axialRot θ (unitVector j))) m := by
  rw [vortGradMap_eq_curlVec, curl_rotation]

private theorem modeAverage_contraction {ι : Type*} [Fintype ι] (ξ : ℤ × ℤ)
    (F : ι → ℝ × ℝ → ℝ) (c : ι → ℝ) (continuousF : ∀ i, Continuous (F i)) :
    modeAverage ξ (fun τ φ (_ : Unit) => ∑ i, c i * F i (τ, φ)) () =
      ∑ i, (c i : ℂ) * modeAverage ξ (fun τ φ (_ : Unit) => F i (τ, φ)) () := by
  let phase (z : ℝ × ℝ) : ℂ :=
    Complex.exp (-(((2 * Real.pi * ξ.1 * z.1 + ξ.2 * z.2 : ℝ) : ℂ) * Complex.I))
  let term (i : ι) (z : ℝ × ℝ) : ℂ := (c i : ℂ) * (phase z * (F i z : ℂ))
  have continuousTerm (i : ι) : Continuous (term i) := by
    dsimp only [term, phase]
    have h := continuousF i
    fun_prop
  have angular (τ : ℝ) :
      (∫ φ in (0 : ℝ)..(2 * Real.pi), phase (τ, φ) * (((∑ i, c i * F i (τ, φ)) : ℝ) : ℂ)) =
        ∑ i, ∫ φ in (0 : ℝ)..(2 * Real.pi), term i (τ, φ) := by
    have eq (φ : ℝ) : phase (τ, φ) * (((∑ i, c i * F i (τ, φ)) : ℝ) : ℂ) = ∑ i, term i (τ, φ) := by
      simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, term]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    simp_rw [eq]
    apply intervalIntegral.integral_finsetSum
    intro i _
    exact ((continuousTerm i).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have temporal (i : ι) :
      IntervalIntegrable (fun τ => ∫ φ in (0 : ℝ)..(2 * Real.pi), term i (τ, φ))
        volume 0 1 := by
    have cont := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun τ φ => term i (τ, φ)) (continuousTerm i) 0 (2 * Real.pi)
    exact cont.intervalIntegrable _ _
  change (1 / (2 * Real.pi) : ℂ) *
    (∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), phase (τ, φ) *
      (((∑ i, c i * F i (τ, φ)) : ℝ) : ℂ)) =
    ∑ i, (c i : ℂ) * ((1 / (2 * Real.pi) : ℂ) *
      ∫ τ in (0 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), phase (τ, φ) * (F i (τ, φ) : ℂ))
  simp_rw [angular]
  rw [intervalIntegral.integral_finsetSum (fun i _ => temporal i)]
  simp only [term, intervalIntegral.integral_const_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

private theorem modeAverage_congr {A B : Type*} (ξ : ℤ × ℤ) (f : ℝ → ℝ → A → ℝ)
    (g : ℝ → ℝ → B → ℝ) (a : A) (b : B) (eq : ∀ τ φ, f τ φ a = g τ φ b) :
    modeAverage ξ f a = modeAverage ξ g b := by
  calc
    _ = modeAverage ξ (fun τ φ (_ : Unit) => f τ φ a) () := rfl
    _ = modeAverage ξ (fun τ φ (_ : Unit) => g τ φ b) () := by
      apply congrArg (fun F : ℝ → ℝ → Unit → ℝ => modeAverage ξ F ())
      funext τ φ _
      exact eq τ φ
    _ = _ := rfl

attribute [local irreducible] modeAverage

/-- The Fourier average commutes with the vorticity contraction in the
co-rotating frame. Continuity is required only for the sampled Hessian
coordinates on the chosen orbit. -/
theorem modeGrad_vorticityGrad (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ξ : ℤ × ℤ) (σ : ℝ) (y : Space)
    (continuousHess : ∀ ijl : Fin 3 × Fin 3 × Fin 3,
      Continuous (fun z : ℝ × ℝ => axialRot (-z.2) (HW (σ + z.1) (axialRot z.2 y)
        (axialRot z.2 (unitVector ijl.2.1)) (axialRot z.2 (unitVector ijl.2.2))) ijl.1))
    (a b : Fin 3) :
    modeGrad ξ (vorticityGradOf HW) σ y (a, b) =
      curlGradOfSecondDeriv (modeSecondDeriv ξ HW σ y) (a, b) := by
  let F (jm : Fin 3 × Fin 3) (z : ℝ × ℝ) := axialRot (-z.2) (HW (σ + z.1) (axialRot z.2 y)
    (axialRot z.2 (unitVector b)) (axialRot z.2 (unitVector jm.1))) jm.2
  let c (jm : Fin 3 × Fin 3) := alternatingSymbol a jm.1 jm.2
  calc
    _ = modeAverage ξ (fun τ φ (_ : Unit) => ∑ i, c i * F i (τ, φ)) () := by
      unfold modeGrad vorticityGradOf
      apply modeAverage_congr
      intro τ φ
      simp only [Fintype.sum_prod_type, c, F, rotatedVortGrad_coord]
    _ = ∑ i, (c i : ℂ) * modeAverage ξ (fun τ φ (_ : Unit) => F i (τ, φ)) () :=
      modeAverage_contraction ξ F c (fun jm => continuousHess (jm.2, b, jm.1))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold curlGradOfSecondDeriv modeSecondDeriv
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
      apply congrArg (fun z : ℂ => (alternatingSymbol a j m : ℂ) * z)
      exact modeAverage_congr ξ _ _ _ _ (fun _ _ => rfl)

theorem labelGrad_zero_vorticityGrad (m : ℕ)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ × ℝ)
    (continuousHess : ∀ ijl : Fin 3 × Fin 3 × Fin 3,
      Continuous (fun z : ℝ × ℝ => axialRot (-z.2) (HW z.1 (axialRot z.2 (planePoint p))
        (axialRot z.2 (unitVector ijl.2.1)) (axialRot z.2 (unitVector ijl.2.2))) ijl.1))
    (a b : Fin 3) :
    labelGrad m (0, 0) (vorticityGradOf HW) p (a, b) =
      curlGradOfSecondDeriv (modeSecondDeriv (0, 0) HW 0 (planePoint p)) (a, b) := by
  simp only [labelGrad, labelHarmonic, labelTime, labelAzimuth, mul_zero, sub_zero, zero_mul]
  exact modeGrad_vorticityGrad HW (0, 0) 0 (planePoint p)
    (fun ijl => by simpa only [zero_add] using continuousHess ijl) a b

end
end AlpogeBuckmaster.Translation.FarFieldVort
