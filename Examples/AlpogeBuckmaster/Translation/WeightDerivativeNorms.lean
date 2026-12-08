import Certificate.WeightDerivativeNorms
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.WeightEnclosure

open Breakdown NumericalCertificates RealNode
open private sumPositions lookup from NumericalCertificates.Real
open private withVars scalarSlot from NumericalCertificates.DSL
open scoped Matrix NNReal ENNReal

noncomputable section

theorem norm_clm_eq_cartesian (L : Space →L[ℝ] ℝ) :
    ‖L‖ = Real.sqrt (∑ i : Fin 3, (L (unitVector i)) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg L)]
  congr 1
  simpa only [EuclideanSpace.basisFun_apply, unitVector] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_dual L

/-- Operator norm of a Hessian with the (x,z) block `[[a,b],[b,d]]`
and the transverse entry `c`. -/
def axialHessianNorm (a b c d : ℝ) : ℝ :=
  let Δ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  max |c| (max |(a + d + Δ) / 2| |(a + d - Δ) / 2|)

private theorem axialMatrix_mem_spectrum (a b c d t : ℝ) :
    t ∈ spectrum ℝ (!![a, 0, b; 0, c, 0; b, 0, d] : Matrix (Fin 3) (Fin 3) ℝ) ↔
      t = c ∨ t = (a + d + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 ∨
        t = (a + d - Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2 := by
  let Δ := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hΔ : Δ ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, isUnit_iff_ne_zero, not_not,
    Matrix.eval_charpoly, Matrix.det_fin_three]
  have hpoly : (t - a) * (t - c) * (t - d) - b * (t - c) * b =
      (t - c) * (t - (a + d + Δ) / 2) * (t - (a + d - Δ) / 2) := by
    linear_combination ((t - c) / 4) * hΔ
  simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply]
  norm_num [Fin.isValue]
  rw [← sub_eq_zero, hpoly]
  simp [Δ, mul_eq_zero, sub_eq_zero, or_assoc]

private theorem norm_clm_eq_of_spectrum (K : Space →L[ℝ] Space) (hK : IsSelfAdjoint K)
    (u v w : ℝ) (h : ∀ t, t ∈ spectrum ℝ K ↔ t = u ∨ t = v ∨ t = w) :
    ‖K‖ = max |u| (max |v| |w|) := by
  let M : ℝ≥0 := ⟨max |u| (max |v| |w|), by positivity⟩
  change ‖K‖ = (M : ℝ)
  suffices hM : (‖K‖₊ : ℝ≥0∞) = (M : ℝ≥0∞) by
    exact congrArg (fun r : ℝ≥0 => (r : ℝ)) (ENNReal.coe_inj.mp hM)
  rw [← K.spectralRadius_eq_nnNorm hK, spectralRadius_eq_of_unital]
  refine le_antisymm (iSup₂_le fun t ht => ?_) ?_
  · have ht' : |t| ≤ (M : ℝ) := by
      rcases (h t).mp ht with rfl | rfl | rfl
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact ENNReal.coe_le_coe.mpr (show ‖t‖₊ ≤ M from ht')
  · have hu := le_biSup (f := fun t : ℝ => (‖t‖₊ : ℝ≥0∞)) ((h u).mpr (Or.inl rfl))
    have hv := le_biSup (f := fun t : ℝ => (‖t‖₊ : ℝ≥0∞)) ((h v).mpr (Or.inr (Or.inl rfl)))
    have hw := le_biSup (f := fun t : ℝ => (‖t‖₊ : ℝ≥0∞)) ((h w).mpr (Or.inr (Or.inr rfl)))
    change ((max ‖u‖₊ (max ‖v‖₊ ‖w‖₊) : ℝ≥0) : ℝ≥0∞) ≤ _
    simpa only [ENNReal.coe_max, max_le_iff] using And.intro hu (And.intro hv hw)

private def hessianOperator (B : Space [×2]→L[ℝ] ℝ) : Space →L[ℝ] Space :=
  InnerProductSpace.continuousLinearMapOfBilin
    ((continuousMultilinearCurryFin1 ℝ Space ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
      B.curryLeft)

private theorem hessianOperator_inner (B : Space [×2]→L[ℝ] ℝ) (x y : Space) :
    inner ℝ (hessianOperator B x) y = B ![x, y] := by
  rw [hessianOperator, InnerProductSpace.continuousLinearMapOfBilin_apply]
  change continuousMultilinearCurryFin1 ℝ Space ℝ (B.curryLeft x) y = _
  rw [continuousMultilinearCurryFin1_apply, ContinuousMultilinearMap.curryLeft_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem norm_hessianOperator (B : Space [×2]→L[ℝ] ℝ) :
    ‖hessianOperator B‖ = ‖B‖ := by
  rw [hessianOperator, InnerProductSpace.continuousLinearMapOfBilin]
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousMultilinearMap.curryLeft_norm]

/-- A Cartesian upper bound that also applies without the axial zero entries. -/
theorem norm_cml_le_frobenius (B : Space [×2]→L[ℝ] ℝ) :
    ‖B‖ ≤ Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, (B ![unitVector i, unitVector j]) ^ 2) := by
  let K := hessianOperator B
  let q : Fin 3 → Space →L[ℝ] ℝ := fun j => (innerSL ℝ (unitVector j)).comp K
  have hinner (x : Space) (j : Fin 3) : inner ℝ (K x) (unitVector j) = K x j := by
    simpa only [EuclideanSpace.basisFun_apply, unitVector] using
      EuclideanSpace.inner_basisFun_real (Fin 3) (K x) j
  have hq (x : Space) (j : Fin 3) : q j x = K x j := by
    simp only [q, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (real_inner_comm _ _).trans (hinner x j)
  have hentry (x : Space) (j : Fin 3) : K x j = B ![x, unitVector j] :=
    (hinner x j).symm.trans (hessianOperator_inner B x (unitVector j))
  rw [← norm_hessianOperator B]
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq, Finset.sum_comm,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj := ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr ((q j).le_opNorm x))
  rw [mul_pow, norm_clm_eq_cartesian, Real.sq_sqrt (by positivity)] at hj
  change (K x j) ^ 2 ≤ _
  rw [hentry]
  simpa only [Real.norm_eq_abs, sq_abs, hq, hentry] using hj

/-- Interpret the finite axial formula for any bilinear derivative with the given
Cartesian coefficients. -/
theorem norm_cml_eq_axial (B : Space [×2]→L[ℝ] ℝ) (a b c d : ℝ)
    (h : ∀ i j : Fin 3, B ![unitVector i, unitVector j] =
      (!![a, 0, b; 0, c, 0; b, 0, d] : Matrix (Fin 3) (Fin 3) ℝ) i j) :
    ‖B‖ = axialHessianNorm a b c d := by
  let K := hessianOperator B
  let M : Matrix (Fin 3) (Fin 3) ℝ := !![a, 0, b; 0, c, 0; b, 0, d]
  let e := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hM : LinearMap.toMatrix e e (K : Module.End ℝ Space) = M := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    change K (EuclideanSpace.basisFun (Fin 3) ℝ j) i = M i j
    rw [← EuclideanSpace.inner_basisFun_real]
    simp only [EuclideanSpace.basisFun_apply]
    change inner ℝ (hessianOperator B (EuclideanSpace.single j 1)) (unitVector i) = M i j
    rw [hessianOperator_inner]
    change B ![unitVector j, unitVector i] = M i j
    rw [h j i]
    fin_cases i <;> fin_cases j <;> rfl
  have hK : IsSelfAdjoint K := by
    apply LinearMap.IsSymmetric.isSelfAdjoint
    have hlin : (K : Module.End ℝ Space) = M.toEuclideanLin := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← hM, Matrix.toLin_toMatrix]
    rw [hlin, Matrix.isSymmetric_toEuclideanLin_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← norm_hessianOperator B]
  refine norm_clm_eq_of_spectrum K hK _ _ _ fun t => ?_
  rw [ContinuousLinearMap.spectrum_eq, ← LinearMap.spectrum_toMatrix _ e, hM]
  exact axialMatrix_mem_spectrum a b c d t

theorem gradientNormRows_eval (v : Fin 3 → ℝ) :
    gradientNormRows.eval (.cons (fun i => v (i 0)) .nil) =
      .cons (fun _ => Real.sqrt (∑ i, (v i) ^ 2)) .nil := by
  change Tuple.cons (F := Tensor) (a := R0) (fun _ =>
    ∑ _ : Coord [], Real.sqrt (∑ i : Coord [3], (v (i 0)) ^ 2)) .nil = _
  rw [sumVector]
  simp [Coord, vecCoord]

private theorem max_eq_arithmetic (x y : ℝ) : (x + y + |x - y|) / 2 = max x y := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem axialHessianNormRows_eval (a b c d : ℝ) :
    axialHessianNormRows.eval (.cons (fun _ => a) (.cons (fun _ => b)
      (.cons (fun _ => c) (.cons (fun _ => d) .nil)))) =
      .cons (fun _ => axialHessianNorm a b c d) .nil := by
  have sub_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (x y : Expr V .real) :
      (x - y).eval env = (x.eval env : ℝ) - y.eval env := rfl
  have div_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (x y : Expr V .real) :
      (x / y).eval env = (x.eval env : ℝ) / y.eval env := rfl
  have sq_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (x : Expr V .real) :
      (x ^ 2).eval env = (x.eval env : ℝ) ^ 2 := rfl
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext o
  simp only [withVars, scalarSlot, Step.eval, selectTensors, sumPositions, Tuple.get, lookup,
    sub_eval, div_eval, sq_eval, Expr.eval_magnitude_real, Expr.eval]
  simp [axialHessianNorm, max_eq_arithmetic, Coord]

end
end AlpogeBuckmaster.Translation.WeightEnclosure
