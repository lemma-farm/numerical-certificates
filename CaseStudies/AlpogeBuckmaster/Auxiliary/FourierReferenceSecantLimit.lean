import Translation.FourierReferenceCandidate

namespace AlpogeBuckmaster.Translation.FourierReference

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak Filter Set
open scoped Topology
noncomputable section

/-- The three Cartesian velocity increments use one common positive step. -/
def increment (f : Space → Fin 3 → ℂ) (y : Space) (h : ℝ) (ij : Fin 3 × Fin 3) : ℂ :=
  f (y+h • unitVector ij.2) ij.1 - f y ij.1

def coordinateSecant (f : Space → Fin 3 → ℂ) (y : Space) (h : ℝ) (ij : Fin 3 × Fin 3) : ℂ :=
  h⁻¹ • increment f y h ij

/-- Spatial regularity of the active complex keys, including all chart joins. -/
def DifferentiableKeys (P : ShapeParams) (D : TimeFieldData) : Prop :=
  ∀ κ ∈ D.keys, ∀ σ, Differentiable ℝ (keyVector P κ (D.amp κ) σ)

theorem modeGrad_isDerivative (d : CellLayerData k C nE nM) (F : GivenShapeEntry k)
    (modes : ReferenceModes d F) (regular : DifferentiableKeys F.params F.model)
    (ξ : Harmonic) (σ : ℝ) (y : Space) :
    let A := ∑ κ ∈ matchingKeys 19 F.model ξ, fderiv ℝ (keyVector F.params κ (F.model.amp κ) σ) y
    HasFDerivAt (modeVel ξ d.given σ) A y ∧
      ∀ ij, A (unitVector ij.2) ij.1 = modeGrad ξ (gradField d.given) σ y ij := by
  intro A
  refine ⟨?_, ?_⟩
  · have eq := funext (modes.velocity ξ σ)
    rw [eq]
    refine HasFDerivAt.fun_sum ?_
    intro κ hκ
    exact (regular κ (Finset.mem_filter.mp hκ).1 σ y).hasFDerivAt
  · intro ij
    rw [modes.gradient]
    simp only [A, sum_apply, Finset.sum_apply]

theorem tendsto_coordinateSecant (f : Space → Fin 3 → ℂ) (y : Space)
    (A : Space →L[ℝ] (Fin 3 → ℂ)) (hd : HasFDerivAt f A y) (ij : Fin 3 × Fin 3) :
    Tendsto (fun h => coordinateSecant f y h ij) (𝓝[>] (0 : ℝ))
      (𝓝 (A (unitVector ij.2) ij.1)) := by
  exact (tendsto_pi_nhds.mp (hd.hasLineDerivAt (unitVector ij.2)).tendsto_slope_zero_right) ij.1

theorem tendsto_modeSecant (d : CellLayerData k C nE nM) (F : GivenShapeEntry k)
    (modes : ReferenceModes d F) (regular : DifferentiableKeys F.params F.model)
    (ξ : Harmonic) (σ : ℝ) (y : Space) (ij : Fin 3 × Fin 3) :
    Tendsto (fun h => coordinateSecant (modeVel ξ d.given σ) y h ij) (𝓝[>] (0 : ℝ))
      (𝓝 (modeGrad ξ (gradField d.given) σ y ij)) := by
  obtain ⟨deriv, val⟩ := modeGrad_isDerivative d F modes regular ξ σ y
  rw [← val ij]
  exact tendsto_coordinateSecant _ y _ deriv ij

/-- A complex lift of the real field's Cartesian derivative coordinates. -/
def complexGradient (A : Space →L[ℝ] Space) (ij : Fin 3 × Fin 3) : ℂ := A (unitVector ij.2) ij.1

theorem tendsto_realSecant (f : Space → Space) (y : Space) (hd : DifferentiableAt ℝ f y)
    (ij : Fin 3 × Fin 3) :
    Tendsto (fun h => coordinateSecant (fun x i => (f x i : ℂ)) y h ij) (𝓝[>] (0 : ℝ))
      (𝓝 (complexGradient (fderiv ℝ f y) ij)) := by
  have slope := (hd.hasFDerivAt.hasLineDerivAt (unitVector ij.2)).tendsto_slope_zero_right
  have coord (v : Space) : ContinuousAt (fun v : Space => (v ij.1 : ℂ)) v :=
    (Complex.continuous_ofReal.comp (PiLp.continuous_apply _ _ ij.1)).continuousAt
  convert (coord _).tendsto.comp slope using 1
  · ext h
    simp [coordinateSecant, increment, Complex.real_smul, PiLp.sub_apply]
  · rfl

theorem curlOfGrad_complexGradient (A : Space →L[ℝ] Space) (i : Fin 3) :
    curlOfGrad (complexGradient A) i = (curlVec A i : ℂ) := by
  simp [curlOfGrad, complexGradient, curlVec, unitVector, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
    Pi.single_apply, mul_ite]

theorem amplitude_tendsto {I : Type*} [Fintype I] {L : Filter ℝ}
    {u : ℝ → I → ℂ} {a : I → ℂ} (h : ∀ i, Tendsto (fun t => u t i) L (𝓝 (a i))) :
    Tendsto (fun t => Real.sqrt (cnormSq (u t))) L (𝓝 (Real.sqrt (cnormSq a))) :=
  (tendsto_finsetSum Finset.univ fun i _ => (h i).norm.pow 2).sqrt

theorem curl_tendsto {L : Filter ℝ} {u : ℝ → Fin 3 × Fin 3 → ℂ} {a : Fin 3 × Fin 3 → ℂ}
    (h : ∀ ij, Tendsto (fun t => u t ij) L (𝓝 (a ij))) (i : Fin 3) :
    Tendsto (fun t => curlOfGrad (u t) i) L (𝓝 (curlOfGrad a i)) :=
  tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun l _ =>
    tendsto_const_nhds.mul (h (l,j))

/-- A tested curvature remainder proportional to the step vanishes at the
same one-sided limit. The step radius may be any positive finite scalar. -/
theorem le_of_secantBounds {f : ℝ → ℝ} {a b curvature radius : ℝ} (hr : 0 < radius)
    (lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 a))
    (enclose : ∀ h ∈ Set.Ioo 0 radius, f h ≤ b+h*curvature) : a ≤ b := by
  have rhs : Tendsto (fun h : ℝ => b+h*curvature) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
    have id_lim : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := b)).add (id_lim.mul_const curvature)
  apply le_of_tendsto_of_tendsto lim rhs
  have upper : Set.Iio radius ∈ 𝓝[>] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
  filter_upwards [self_mem_nhdsWithin, upper] with h lo hi
  exact enclose h ⟨lo, hi⟩

end
end AlpogeBuckmaster.Translation.FourierReference
