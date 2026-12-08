module
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

namespace AlpogeBuckmaster.Translation.RowMixSpectral
open Matrix Unitary
noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℝ}

/-- The normalized row coefficients carry the inverse Gram quadratic form. -/
theorem inverseSqrt_spec (hG : G.PosDef) :
    let M := hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹)
    Mᵀ = M ∧ M * G * M = 1 ∧ Mᵀ * M = G⁻¹ := by
  intro M
  let h := hG.isHermitian
  let U := conjStarAlgAut ℝ (Matrix n n ℝ) h.eigenvectorUnitary
  let d : n → ℝ := h.eigenvalues
  let r : n → ℝ := fun i => (Real.sqrt (d i))⁻¹
  have hM : M = U (Matrix.diagonal r) := by
    simp [M, Matrix.IsHermitian.cfc, U, r, d, Function.comp_def]
  have hD : G = U (Matrix.diagonal d) := by
    rw [h.spectral_theorem]
    simp [U, d]
  have symm : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      hM, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    simp
  have normalize (i : n) : d i * (r i * r i) = 1 := by
    have hp : 0 < d i := hG.eigenvalues_pos i
    dsimp only [r]
    rw [← mul_inv, Real.mul_self_sqrt hp.le]
    exact mul_inv_cancel₀ hp.ne'
  refine ⟨symm, ?_, ?_⟩
  · rw [hM, hD, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← map_one U, ← Matrix.diagonal_one]
    apply congrArg (fun f : n → ℝ => U (Matrix.diagonal f))
    funext i
    change r i * d i * r i = 1
    rw [mul_comm (r i) (d i), mul_assoc]
    exact normalize i
  · rw [symm]
    symm
    apply Matrix.inv_eq_right_inv
    rw [hM, hD, ← map_mul, ← map_mul, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, ← map_one U, ← Matrix.diagonal_one]
    exact congrArg (fun f : n → ℝ => U (Matrix.diagonal f)) (funext normalize)

theorem inverseSqrt_quad (hG : G.PosDef) (x : n → ℝ) :
    let M := hG.isHermitian.cfc (fun a => (Real.sqrt a)⁻¹)
    (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = x ⬝ᵥ (G⁻¹ *ᵥ x) := by
  intro M
  have h : Mᵀ * M = G⁻¹ := (inverseSqrt_spec hG).2.2
  rw [← Matrix.dotProduct_transpose_mulVec M x (M *ᵥ x), Matrix.mulVec_mulVec, h]

theorem inverseSqrt_posDef (hG : G.PosDef) :
    (hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹)).PosDef := by
  rw [Matrix.IsHermitian.cfc, conjStarAlgAut_apply, isUnit_coe.posDef_star_right_conjugate_iff,
    Matrix.posDef_diagonal_iff]
  intro i
  change 0 < (Real.sqrt (hG.isHermitian.eigenvalues i))⁻¹
  exact inv_pos.mpr (Real.sqrt_pos.mpr (hG.eigenvalues_pos i))

private theorem sqrt_square {A : Matrix n n ℝ} (hA : A.PosDef) :
    cfc Real.sqrt (A ^ 2) = A := by
  have pos (x : ℝ) (hx : x ∈ spectrum ℝ A) : 0 < x := by
    rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hA.eigenvalues_pos i
  calc
    _ = cfc (fun x : ℝ => Real.sqrt (x ^ 2)) A :=
      (cfc_comp_pow Real.sqrt 2 A Real.continuous_sqrt.continuousOn hA.isHermitian.isSelfAdjoint).symm
    _ = cfc (fun x : ℝ => x) A :=
      cfc_congr (fun x hx => Real.sqrt_sq (pos x hx).le)
    _ = A := cfc_id' ℝ A (p := IsSelfAdjoint) (ha := hA.isHermitian.isSelfAdjoint)

/-- A positive factor that whitens the checked Gram matrix equals the normalization. -/
theorem inverseSqrt_eq_of_sandwich (hG : G.PosDef) {F : Matrix n n ℝ}
    (hF : F.PosDef) (normalize : F * G * F = 1) :
    hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹) = F := by
  let M := hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹)
  have factors : F * F = G⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    simpa only [mul_assoc] using mul_eq_one_comm.mp normalize
  have hm : Mᵀ = M := (inverseSqrt_spec hG).1
  have hM : Mᵀ * M = G⁻¹ := (inverseSqrt_spec hG).2.2
  rw [hm] at hM
  have hsq : M ^ 2 = F ^ 2 := by
    rw [pow_two, pow_two, factors, hM]
  calc
    M = cfc Real.sqrt (M ^ 2) := (sqrt_square (inverseSqrt_posDef hG)).symm
    _ = cfc Real.sqrt (F ^ 2) := congrArg (cfc Real.sqrt) hsq
    _ = F := sqrt_square hF

end
end AlpogeBuckmaster.Translation.RowMixSpectral
