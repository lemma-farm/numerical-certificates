import PaperDefinitions

namespace AlpogeBuckmaster.Translation.FourierReference
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak
open Classical
noncomputable section

abbrev Harmonic := ℤ × ℤ

/-- Keep every key with the selected temporal and azimuthal frequencies.
Different radial-phase indices can contribute to the same harmonic. -/
def matchingKeys (m : ℕ) (D : TimeFieldData) (ξ : Harmonic) : Finset FieldKey :=
  D.keys.filter (fun κ => labelHarmonic m κ.label = ξ)

theorem labelHarmonic_injective {m : ℕ} (hm : m ≠ 0) : Function.Injective (labelHarmonic m) := by
  intro a b h
  have az := congrArg Prod.snd h
  change a.1 * (m : ℤ) = b.1 * (m : ℤ) at az
  have h₁ : a.1 = b.1 := mul_right_cancel₀ (by exact_mod_cast hm) az
  have time := congrArg Prod.fst h
  change 2*a.2-a.1 = 2*b.2-b.1 at time
  exact Prod.ext h₁ (by omega)

/-- For the decoded azimuthal order, filtering by lattice label and by its
physical Fourier frequencies selects the same keys. -/
theorem matchingKeys_label (D : TimeFieldData) (l : ℤ × ℤ) :
    matchingKeys 19 D (labelHarmonic 19 l) = D.keys.filter (fun κ => κ.label = l) := by
  ext κ
  simp only [matchingKeys, Finset.mem_filter, (labelHarmonic_injective (by decide : (19 : ℕ) ≠ 0)).eq_iff]

abbrev wave (ξ : Harmonic) (τ φ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * (ξ.1 : ℝ) * τ + (ξ.2 : ℝ) * φ : ℝ) : ℂ) * Complex.I)

/-- Orthogonality for the real part of the paper's finite complex waves. The
negative-frequency term accounts for the real-part projection. -/
def ProjectsWaves : Prop :=
  ∀ (α β : Type) (s : Finset α) (ν : α → Harmonic) (w : α → ℂ)
    (f : ℝ → ℝ → β → ℝ) (b : β),
    (∀ τ φ, f τ φ b = ∑ a ∈ s, (wave (ν a) τ φ * w a).re) →
    ∀ ξ, modeAverage ξ f b = ∑ a ∈ s,
      ((if ξ = ν a then w a / 2 else 0) + (if ξ = -ν a then starRingEnd ℂ (w a) / 2 else 0))

def VelocityFormula (P : ShapeParams) (D : TimeFieldData) : Prop :=
  ∀ ξ σ y, modeVel ξ (shapeInfoField P D) σ y =
    ∑ κ ∈ matchingKeys P.azimuthOrder D ξ, keyVector P κ (D.amp κ) σ y

/-- Any finite harmonic set covering the decoded keys gives the same
pointwise real-field expansion. -/
theorem velocity_span (P : ShapeParams) (D : TimeFieldData) (modes : VelocityFormula P D)
    (S : Finset Harmonic) (cover : harmonicsOf P.azimuthOrder D ⊆ S) (σ : ℝ) (y : Space) (i : Fin 3) :
    shapeInfoField P D σ y i = ∑ ξ ∈ S, (modeVel ξ (shapeInfoField P D) σ y i).re := by
  let f (κ : FieldKey) := keyVector P κ (D.amp κ) σ y i
  have h (κ : FieldKey) (hk : κ ∈ D.keys) : labelHarmonic P.azimuthOrder κ.label ∈ S :=
    cover (Finset.mem_image_of_mem _ hk)
  have grouping : (∑ ξ ∈ S, ∑ κ ∈ matchingKeys P.azimuthOrder D ξ, f κ) = ∑ κ ∈ D.keys, f κ :=
    Finset.sum_fiberwise_of_maps_to h f
  unfold VelocityFormula at modes
  simp_rw [modes, Finset.sum_apply]
  change Complex.reCLM ((∑ κ ∈ D.keys, keyVector P κ (D.amp κ) σ y) i) =
    ∑ ξ ∈ S, Complex.reCLM (∑ κ ∈ matchingKeys P.azimuthOrder D ξ, f κ)
  rw [Finset.sum_apply, ← map_sum, grouping]

/-- The corotated gradient samples are the real parts of the derivative waves. -/
def GradientWaves (P : ShapeParams) (D : TimeFieldData) : Prop :=
  ∀ (σ : ℝ) (y : Space) (τ φ : ℝ) (ij : Fin 3 × Fin 3),
    axialRot (-φ) (gradField (shapeInfoField P D) (σ + τ) (axialRot φ y)
      (axialRot φ (unitVector ij.2))) ij.1 =
      ∑ κ ∈ D.keys, (wave (labelHarmonic P.azimuthOrder κ.label) τ φ *
        fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector ij.2) ij.1).re

/-- The second derivative carries the same character with both test directions rotated. -/
def HessianWaves (P : ShapeParams) (D : TimeFieldData) : Prop :=
  ∀ (σ : ℝ) (y : Space) (τ φ : ℝ) (ijl : Fin 3 × Fin 3 × Fin 3),
    axialRot (-φ) (shapeHess P D (σ + τ) (axialRot φ y) (axialRot φ (unitVector ijl.2.1))
      (axialRot φ (unitVector ijl.2.2))) ijl.1 =
      ∑ κ ∈ D.keys, (wave (labelHarmonic P.azimuthOrder κ.label) τ φ *
        keyHess P κ (D.amp κ) σ y (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1).re

def ConjugateKeys (P : ShapeParams) (D : TimeFieldData) : Prop :=
  ∀ κ ∈ D.keys, ∀ σ y,
    keyVector P κ.negKey (D.amp κ.negKey) σ y = fun i => starRingEnd ℂ (keyVector P κ (D.amp κ) σ y i)

private theorem negKey_negKey (κ : FieldKey) : κ.negKey.negKey = κ := by
  obtain ⟨⟨a,b⟩,j⟩ := κ
  simp [FieldKey.negKey]

private theorem harmonic_negKey (m : ℕ) (κ : FieldKey) :
    labelHarmonic m κ.negKey.label = -labelHarmonic m κ.label := by
  obtain ⟨⟨a,b⟩,j⟩ := κ
  ext
  · simp [labelHarmonic,labelTime,FieldKey.negKey]
    ring
  · simp [labelHarmonic,labelAzimuth,FieldKey.negKey]

/-- Reindexing by conjugate keys combines the two half-coefficients into the
ordinary Fourier coefficient, including self-conjugate zero modes. -/
theorem project_keys {β : Type} (project : ProjectsWaves) (m : ℕ) (D : TimeFieldData) (hD : IsTimeFieldData D)
    (w : FieldKey → ℂ) (conj : ∀ κ ∈ D.keys, w κ.negKey = starRingEnd ℂ (w κ))
    (f : ℝ → ℝ → β → ℝ) (b : β)
    (hf : ∀ τ φ, f τ φ b = ∑ κ ∈ D.keys, (wave (labelHarmonic m κ.label) τ φ * w κ).re) (ξ : Harmonic) :
    modeAverage ξ f b = ∑ κ ∈ matchingKeys m D ξ, w κ := by
  let h (κ : FieldKey) := labelHarmonic m κ.label
  have reindex : (∑ κ ∈ D.keys, if ξ = -h κ then starRingEnd ℂ (w κ) / 2 else 0) =
      ∑ κ ∈ D.keys, if ξ = h κ then w κ / 2 else 0 := by
    refine Finset.sum_nbij' FieldKey.negKey FieldKey.negKey (fun κ hk => (hD.keys_neg κ).mp hk)
      (fun κ hk => (hD.keys_neg κ).mp hk) (fun κ _ => negKey_negKey κ) (fun κ _ => negKey_negKey κ) ?_
    intro κ hk
    rw [show h κ.negKey = -h κ from harmonic_negKey m κ, conj κ hk]
  rw [project FieldKey β D.keys h w f b hf, Finset.sum_add_distrib, reindex, ← Finset.sum_add_distrib]
  simp only [matchingKeys, Finset.sum_filter]
  refine Finset.sum_congr rfl fun κ _ => ?_
  by_cases eq : h κ = ξ
  · rw [show labelHarmonic m κ.label = ξ from eq, ite_eq_left eq.symm, ite_eq_left rfl]
    ring
  · rw [ite_eq_right (Ne.symm eq), ite_eq_right eq, zero_add]

private def conjugation : (Fin 3 → ℂ) ≃L[ℝ] (Fin 3 → ℂ) :=
  ContinuousLinearEquiv.piCongrRight (fun _ => Complex.conjCLE)

private def gradientConjugation : (Space →L[ℝ] (Fin 3 → ℂ)) ≃L[ℝ] (Space →L[ℝ] (Fin 3 → ℂ)) :=
  (ContinuousLinearEquiv.refl ℝ Space).arrowCongr conjugation

private theorem derivative_conjugation (f : Space → Fin 3 → ℂ) :
    fderiv ℝ (conjugation ∘ f) = gradientConjugation ∘ fderiv ℝ f := by
  funext y
  rw [conjugation.comp_fderiv]
  rfl

private theorem gradient_neg (P : ShapeParams) (D : TimeFieldData) (conj : ConjugateKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) (y u : Space) (i : Fin 3) :
    fderiv ℝ (keyVector P κ.negKey (D.amp κ.negKey) σ) y u i =
      starRingEnd ℂ (fderiv ℝ (keyVector P κ (D.amp κ) σ) y u i) := by
  rw [show keyVector P κ.negKey (D.amp κ.negKey) σ =
    conjugation ∘ keyVector P κ (D.amp κ) σ from funext (conj κ hk σ), derivative_conjugation]
  rfl

private theorem hessian_neg (P : ShapeParams) (D : TimeFieldData) (conj : ConjugateKeys P D)
    (κ : FieldKey) (hk : κ ∈ D.keys) (σ : ℝ) (y u v : Space) (i : Fin 3) :
    keyHess P κ.negKey (D.amp κ.negKey) σ y u v i =
      starRingEnd ℂ (keyHess P κ (D.amp κ) σ y u v i) := by
  rw [keyHess, keyHess, show keyVector P κ.negKey (D.amp κ.negKey) σ =
    conjugation ∘ keyVector P κ (D.amp κ) σ from funext (conj κ hk σ), derivative_conjugation,
    gradientConjugation.comp_fderiv]
  rfl

private theorem planeOf_rotation (φ : ℝ) (y : Space) : KnotZero.planeOf (axialRot φ y) = KnotZero.planeOf y := by
  have x : axialRot φ y 0 = Real.cos φ * y 0 - Real.sin φ * y 1 := by simp [axialRot, unitVector]
  have z : axialRot φ y 1 = Real.sin φ * y 0 + Real.cos φ * y 1 := by simp [axialRot, unitVector]
  have w : axialRot φ y 2 = y 2 := by simp [axialRot, unitVector]
  have eq : (Real.cos φ * y 0 - Real.sin φ * y 1)^2 + (Real.sin φ * y 0 + Real.cos φ * y 1)^2 =
      (Real.sin φ^2 + Real.cos φ^2) * (y 0^2+y 1^2) := by ring
  simp only [KnotZero.planeOf, x,z,w,eq,Real.sin_sq_add_cos_sq,one_mul]

private theorem axialRot_zero (φ : ℝ) : axialRot φ (0 : Space) = 0 := by simp [axialRot]

/-- On each fixed rotation orbit the knot-cut Hessian has continuous
time-angle samples. This also supplies the integrability for contracting the
Fourier coefficients with the alternating symbol. -/
theorem continuous_rotatedHess (P : ShapeParams) (D : TimeFieldData) (hessian : HessianWaves P D)
    (σ : ℝ) (y : Space) (ijl : Fin 3 × Fin 3 × Fin 3) :
    Continuous (fun t : ℝ × ℝ =>
      axialRot (-t.2) (knotZeroHess P D (σ + t.1) (axialRot t.2 y)
        (axialRot t.2 (unitVector ijl.2.1)) (axialRot t.2 (unitVector ijl.2.2))) ijl.1) := by
  by_cases knot : KnotZero.planeOf y ∈ mirrorKnots P D
  · simpa only [knotZeroHess, KnotZero.zeroOn, planeOf_rotation, ite_eq_left knot,
      zero_apply, axialRot_zero, PiLp.zero_apply] using
      (continuous_const : Continuous fun _ : ℝ × ℝ => (0 : ℝ))
  · have continuousWave (κ : FieldKey) :
        Continuous (fun t : ℝ × ℝ => (wave (labelHarmonic P.azimuthOrder κ.label) t.1 t.2 *
          keyHess P κ (D.amp κ) σ y (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1).re) := by
      dsimp only [wave]
      fun_prop
    convert (continuous_finsetSum D.keys fun κ _ => continuousWave κ) using 1
    funext t
    simpa only [knotZeroHess, KnotZero.zeroOn, planeOf_rotation, ite_eq_right knot] using hessian σ y t.1 t.2 ijl

/-- The knot cut is constant around each rotation orbit, so at a cut point
all Fourier coefficients of the installed Hessian vanish. -/
theorem modeSecondDeriv_zeroOn (N : Set (ℝ × ℝ)) (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (ξ : Harmonic) (σ : ℝ) (y : Space) :
    modeSecondDeriv ξ (KnotZero.zeroOn N H) σ y =
      if KnotZero.planeOf y ∈ N then 0 else modeSecondDeriv ξ H σ y := by
  by_cases knot : KnotZero.planeOf y ∈ N
  · rw [ite_eq_left knot]
    funext ijl
    simp [modeSecondDeriv,modeAverage,KnotZero.zeroOn,planeOf_rotation,knot,axialRot_zero]
  · simp [modeSecondDeriv,KnotZero.zeroOn,planeOf_rotation,knot]

structure ExactModes (P : ShapeParams) (D : TimeFieldData) : Prop where
  velocity : VelocityFormula P D
  gradient : ∀ ξ σ y ij, modeGrad ξ (gradField (shapeInfoField P D)) σ y ij =
    ∑ κ ∈ matchingKeys P.azimuthOrder D ξ, fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector ij.2) ij.1
  hessian : ∀ ξ σ y ijl, modeSecondDeriv ξ (knotZeroHess P D) σ y ijl =
    if KnotZero.planeOf y ∈ mirrorKnots P D then 0 else
      ∑ κ ∈ matchingKeys P.azimuthOrder D ξ, keyHess P κ (D.amp κ) σ y
        (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1

/-- Exact mode extraction from the finite keys, with the sign convention of
the Fourier projector and the reference Hessian's prescribed knot values. -/
theorem exactModes (project : ProjectsWaves) (P : ShapeParams) (D : TimeFieldData) (hD : IsTimeFieldData D)
    (velocity : VelocityFormula P D) (gradient : GradientWaves P D) (hessian : HessianWaves P D)
    (conj : ConjugateKeys P D) : ExactModes P D := by
  refine ⟨velocity, ?_, ?_⟩
  · intro ξ σ y ij
    let w (κ : FieldKey) := fderiv ℝ (keyVector P κ (D.amp κ) σ) y (unitVector ij.2) ij.1
    exact project_keys project P.azimuthOrder D hD w
      (fun κ hk => gradient_neg P D conj κ hk σ y _ _) _ ij (gradient σ y · · ij) ξ
  · intro ξ σ y ijl
    rw [knotZeroHess, modeSecondDeriv_zeroOn]
    split_ifs with knot
    · rfl
    · let w (κ : FieldKey) := keyHess P κ (D.amp κ) σ y (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1
      exact project_keys project P.azimuthOrder D hD w
        (fun κ hk => hessian_neg P D conj κ hk σ y _ _ _) _ ijl (hessian σ y · · ijl) ξ

end
end AlpogeBuckmaster.Translation.FourierReference
