import Translation.FourierReferenceTensor

namespace AlpogeBuckmaster.Translation.FourierReference

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape ProfileField
open private gradient_neg hessian_neg from Translation.FourierReference
noncomputable section

private def spaceFlipLinear : Space →ₗ[ℝ] Space where
  toFun := flipPoint
  map_add' x y := by
    ext i
    change flipPoint (x + y) i = flipPoint x i + flipPoint y i
    simp [flipPoint_apply, mul_add]
  map_smul' c x := by
    ext i
    change flipPoint (c • x) i = c * flipPoint x i
    simp [flipPoint_apply, mul_left_comm]

private def spaceFlip : Space ≃L[ℝ] Space :=
  (LinearEquiv.ofInvolutive spaceFlipLinear flipPoint_involutive).toContinuousLinearEquiv

private def outputFlipLinear : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) where
  toFun f i := (frameSign i : ℂ) * f i
  map_add' f g := funext fun i => by simp [mul_add]
  map_smul' c f := funext fun i => by simp [Complex.real_smul, mul_left_comm]

private def outputFlip : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
  (LinearEquiv.ofInvolutive outputFlipLinear (by
    intro f
    funext i
    change (frameSign i : ℂ) * ((frameSign i : ℂ) * f i) = f i
    by_cases h : i = 0 <;> simp [frameSign, h])).toContinuousLinearEquiv

private theorem spaceFlip_unit (j : Fin 3) : spaceFlip (unitVector j) = frameSign j • unitVector j := by
  ext i
  change flipPoint (unitVector j) i = (frameSign j • unitVector j) i
  by_cases h : i = j
  · subst i
    simp [flipPoint_apply, unitVector]
  · simp [flipPoint_apply, unitVector, h]

private theorem fderiv_reflect {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] X) (B : Y ≃L[ℝ] Y) (f : X → Y) :
    fderiv ℝ (B ∘ (f ∘ A)) = fun x => (A.symm.arrowCongr B) (fderiv ℝ f (A x)) := by
  funext x
  rw [B.comp_fderiv, A.comp_right_fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change B (fderiv ℝ f (A x) (A v)) = B (fderiv ℝ f (A x) (A.symm.symm v))
  rw [ContinuousLinearEquiv.symm_symm]

private theorem key_reflect (P : ShapeParams) (D : TimeFieldData) (flip : FlipKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) :
    keyVector P κ.flipKey (D.amp κ.flipKey) σ =
      outputFlip ∘ (keyVector P κ (D.amp κ) σ ∘ spaceFlip) :=
  funext fun x => funext (flip κ hk σ x)

/-- A reflected gradient coordinate acquires one sign for its output and
one for its derivative direction. -/
theorem gradient_flip_basis (P : ShapeParams) (D : TimeFieldData) (flip : FlipKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) (y : Space) (i j : Fin 3) :
    fderiv ℝ (keyVector P κ.flipKey (D.amp κ.flipKey) σ) y (unitVector j) i =
      (frameSign i : ℂ) * frameSign j * fderiv ℝ (keyVector P κ (D.amp κ) σ) (flipPoint y) (unitVector j) i := by
  rw [key_reflect P D flip κ hk σ, fderiv_reflect]
  change (frameSign i : ℂ) * fderiv ℝ (keyVector P κ (D.amp κ) σ) (flipPoint y)
    (spaceFlip (unitVector j)) i = _
  rw [spaceFlip_unit, map_smul]
  simp [Complex.real_smul, mul_assoc]

/-- A reflected Hessian coordinate acquires the signs of the output and
both Cartesian derivative directions. -/
theorem hessian_flip_basis (P : ShapeParams) (D : TimeFieldData) (flip : FlipKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) (y : Space) (i j l : Fin 3) :
    keyHess P κ.flipKey (D.amp κ.flipKey) σ y (unitVector j) (unitVector l) i =
      (frameSign i : ℂ) * frameSign j * frameSign l *
        keyHess P κ (D.amp κ) σ (flipPoint y) (unitVector j) (unitVector l) i := by
  rw [keyHess, key_reflect P D flip κ hk σ, fderiv_reflect]
  change (fderiv ℝ ((spaceFlip.symm.arrowCongr outputFlip) ∘
    ((fderiv ℝ (keyVector P κ (D.amp κ) σ)) ∘ spaceFlip)) y (unitVector j)) (unitVector l) i = _
  rw [fderiv_reflect]
  change (frameSign i : ℂ) * keyHess P κ (D.amp κ) σ (flipPoint y)
    (spaceFlip (unitVector j)) (spaceFlip (unitVector l)) i = _
  rw [spaceFlip_unit, spaceFlip_unit, map_smul, map_smul]
  simp only [smul_apply, Pi.smul_apply, Complex.real_smul]
  ring

theorem gradient_conjugate_basis (P : ShapeParams) (D : TimeFieldData) (conj : ConjugateKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) (y : Space) (i j : Fin 3) :
    fderiv ℝ (keyVector P κ.negKey (D.amp κ.negKey) σ) y (unitVector j) i =
      starRingEnd ℂ (fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector j) i) :=
  gradient_neg P D conj κ hk σ y (unitVector j) i

theorem hessian_conjugate_basis (P : ShapeParams) (D : TimeFieldData) (conj : ConjugateKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) (y : Space) (i j l : Fin 3) :
    keyHess P κ.negKey (D.amp κ.negKey) σ y (unitVector j) (unitVector l) i =
      starRingEnd ℂ (keyHess P κ (D.amp κ) σ y (unitVector j) (unitVector l) i) :=
  hessian_neg P D conj κ hk σ y (unitVector j) (unitVector l) i

end
end AlpogeBuckmaster.Translation.FourierReference
