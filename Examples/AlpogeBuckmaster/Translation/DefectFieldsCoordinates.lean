import PaperDefinitions

namespace AlpogeBuckmaster.Translation.DefectFields
open Breakdown Breakdown.CellReduction.Instantiation

set_option autoImplicit false

/-- The coordinate of the Euclidean gradient is the corresponding directional derivative. -/
theorem gradient_coord (p : Space → ℝ) (y : Space) (i : Fin 3) :
    gradient p y i = fderiv ℝ p y (unitVector i) := by
  rw [← EuclideanSpace.inner_basisFun_real, inner_gradient_left, EuclideanSpace.basisFun_apply]
  rfl

private theorem sum_coord {α : Type*} (s : Finset α) (v : α → Space) (i : Fin 3) :
    (∑ j ∈ s, v j) i = ∑ j ∈ s, v j i :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) v s

private theorem clm_coord (A : Space →L[ℝ] Space) (v : Space) (i : Fin 3) :
    A v i = ∑ j : Fin 3, A (unitVector j) i * v j := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum, sum_coord]
  simp [EuclideanSpace.basisFun_apply, unitVector, mul_comm]

private theorem inner_coord (u v : Space) : inner ℝ u v = ∑ j : Fin 3, u j * v j := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem inner_gradient_coord {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    gradient (fun z => inner ℝ (f z) (g z)) y i =
      ∑ j : Fin 3, (fderiv ℝ f y (unitVector i) j * g y j +
        fderiv ℝ g y (unitVector i) j * f y j) := by
  rw [gradient_coord, fderiv_inner_apply ℝ hf hg, inner_coord, inner_coord, Finset.sum_add_distrib]
  simp [mul_comm, add_comm]

private theorem half_inner_gradient_coord {f g : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ g y) (i : Fin 3) :
    gradient (fun z => inner ℝ (f z) (g z) / 2) y i =
      (∑ j : Fin 3, (fderiv ℝ f y (unitVector i) j * g y j +
        fderiv ℝ g y (unitVector i) j * f y j)) / 2 := by
  simp only [gradient_coord, div_eq_mul_inv]
  rw [fderiv_mul_const (hf.inner ℝ hg), smul_apply, smul_eq_mul,
    ← gradient_coord, inner_gradient_coord hf hg, mul_comm]

private theorem kinetic_coord {f : Space → Space} {y : Space}
    (hf : DifferentiableAt ℝ f y) (i : Fin 3) :
    gradient (fun z => ‖f z‖ ^ 2 / 2) y i =
      ∑ j : Fin 3, fderiv ℝ f y (unitVector i) j * f y j := by
  simp only [← real_inner_self_eq_norm_sq, half_inner_gradient_coord hf hf, Finset.sum_add_distrib]
  ring

/-- Expand the centre defect in Cartesian coordinates at the evaluation point. -/
theorem centreDefect_apply {k : ℕ} (freq : ℝ) (lam : Fin k → ℝ)
    (b : Fin k → ℝ → Space → Space) (W : ℝ → Space → Space)
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ → Space → ℝ)
    (σ : ℝ) (y : Space) (hW : DifferentiableAt ℝ (W σ) y) (i : Fin 3) :
    centreDefect freq lam b W H p σ y i =
      freq * timeDeriv W σ y i + W σ y i / 2 +
        (∑ j : Fin 3, fderiv ℝ (W σ) y (unitVector j) i * (y j / 2 + W σ y j)) -
        (∑ j : Fin 3, H σ y (unitVector j) (unitVector j) i) +
        (∑ l, lam l * b l σ y i) + fderiv ℝ (p σ) y (unitVector i) -
        (∑ j : Fin 3, fderiv ℝ (W σ) y (unitVector i) j * W σ y j) := by
  simp only [centreDefect, advectionAt, secondDerivTrace, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, sum_coord, clm_coord (fderiv ℝ (W σ) y) y i,
    clm_coord (fderiv ℝ (W σ) y) (W σ y) i, kinetic_coord hW, gradient_coord,
    mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- The authors' linear defect is the coefficient of a single parameter tangent. -/
theorem linearDefect_apply {k : ℕ} (freq freqt : ℝ) (lam : Fin k → ℝ)
    (b : Fin k → ℝ → Space → Space) (W Wt : ℝ → Space → Space)
    (Ht : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) (p : ℝ → Space → ℝ)
    (σ : ℝ) (y : Space) (hW : DifferentiableAt ℝ (W σ) y)
    (hWt : DifferentiableAt ℝ (Wt σ) y) (i : Fin 3) :
    linearDefect freq freqt lam b W Wt Ht p σ y i =
      freq * timeDeriv Wt σ y i + freqt * timeDeriv W σ y i + Wt σ y i / 2 +
        (∑ j : Fin 3, (fderiv ℝ (W σ) y (unitVector j) i * Wt σ y j +
          fderiv ℝ (Wt σ) y (unitVector j) i * (W σ y j + y j / 2))) -
        (∑ j : Fin 3, Ht σ y (unitVector j) (unitVector j) i) +
        (∑ l, lam l * b l σ y i) + fderiv ℝ (p σ) y (unitVector i) -
        (∑ j : Fin 3, (fderiv ℝ (W σ) y (unitVector i) j * Wt σ y j +
          fderiv ℝ (Wt σ) y (unitVector i) j * W σ y j)) := by
  simp only [linearDefect, secondDerivTrace, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, sum_coord, clm_coord (fderiv ℝ (Wt σ) y) y i,
    clm_coord (fderiv ℝ (W σ) y) (Wt σ y) i, clm_coord (fderiv ℝ (Wt σ) y) (W σ y) i,
    inner_gradient_coord hW hWt, gradient_coord,
    mul_add, ← mul_div_assoc, Finset.sum_add_distrib, ← Finset.sum_div]
  ring

/-- Expand a single ordered quadratic term, with the frequency belonging to the first tangent. -/
theorem quadraticDefect_apply (freqt : ℝ) (Wt Wu : ℝ → Space → Space)
    (σ : ℝ) (y : Space) (hWt : DifferentiableAt ℝ (Wt σ) y)
    (hWu : DifferentiableAt ℝ (Wu σ) y) (i : Fin 3) :
    quadraticDefect freqt Wt Wu σ y i =
      freqt * timeDeriv Wu σ y i +
        ∑ j : Fin 3, (fderiv ℝ (Wu σ) y (unitVector j) i * Wt σ y j -
          (fderiv ℝ (Wt σ) y (unitVector i) j * Wu σ y j +
            fderiv ℝ (Wu σ) y (unitVector i) j * Wt σ y j) / 2) := by
  simp only [quadraticDefect, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    clm_coord (fderiv ℝ (Wu σ) y) (Wt σ y) i, half_inner_gradient_coord hWt hWu,
    Finset.sum_sub_distrib, Finset.sum_div]
  ring

end AlpogeBuckmaster.Translation.DefectFields
