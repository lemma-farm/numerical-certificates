import Auxiliary.FarFieldStrain
import Auxiliary.FrozenEnclosureStrain
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.FarFieldStrain

open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus
open ShiftEnclosure (Space3 packedEntry displacement referenceAt)

noncomputable section

/-- Symmetrization preserves the quadratic form of the spatial derivative. -/
theorem strain_quadratic (W : ℝ → Space → Space) (σ : ℝ) (y u : Space) :
    inner ℝ (strainOf W σ y u) u = inner ℝ (fderiv ℝ (W σ) y u) u := by
  rw [strainOf, smul_apply, add_apply, real_inner_smul_left,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm u]
  ring

/-- Checking every projected displacement and every positive slack gives the
upper strain bound at the base point. -/
theorem strain_of_secants (W : ℝ → Space → Space) (σ : ℝ) (y : Space)
    {step bound : ℝ} (hs : 0 < step) (hbound : 0 ≤ bound)
    (tests : ∀ (seed : Space) (ε : ℝ), 0 < ε →
      let h := displacement step seed
      allPositive [[]] (secant.eval (secantInputs bound ε (W σ y) (W σ (y+h)) y (y+h) ‖h‖)))
    (u : Space) : inner ℝ (strainOf W σ y u) u ≤ bound * ‖u‖ ^ 2 := by
  rw [strain_quadratic]
  have lower := FrozenEnclosure.strain_lower_of_displacement (-(W σ)) y hs hbound (u := u)
  have hneg : -bound * ‖u‖ ^ 2 ≤ inner ℝ (fderiv ℝ (-(W σ)) y u) u := by
    apply lower
    intro seed
    let h := displacement step seed
    have weak : 0 ≤ bound * ‖h‖ ^ 2 - inner ℝ (W σ (y+h) - W σ y) h := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε he
      have pos := positive_secant bound ε (W σ y) (W σ (y+h)) y (y+h) ‖h‖ (tests seed ε he)
      simpa only [add_sub_cancel_left] using pos
    change 0 ≤ inner ℝ (- W σ (y+h) - (- W σ y)) h + bound * ‖h‖ ^ 2
    have delta : - W σ (y+h) - (- W σ y) = -(W σ (y+h) - W σ y) := by abel
    rw [delta, inner_neg_left, add_comm, ← sub_eq_add_neg]
    exact weak
  rw [fderiv_neg, neg_apply, inner_neg_left, neg_mul] at hneg
  exact neg_le_neg_iff.mp hneg

attribute [local irreducible] referenceSecants referenceInputs secant secantInputs referenceAt

/-- The reference-field checks give the paper's exterior strain clause on the
same decoded field and the same chart bound. -/
theorem strain_enclosed_of_reference (s : ShiftEnclosure.Layout)
    (w : Tensor (ShiftEnclosure.Data s)) (D : CellLayerData k C nE nM)
    (B : Assembly.FarFieldValueSets) (given_eq : D.given = referenceAt s w)
    (step_pos : 0 < packedEntry w 0 (ShiftEnclosure.offStep s))
    (bound_nonneg : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ θ : ℝ,
      0 ≤ B.strain.eval B.chart (CellCert.CellAnalysis.cylPoint p.1 θ p.2))
    (checks : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ, ∀ seed : Space, ∀ ε : ℝ, 0 < ε →
      let y := CellCert.CellAnalysis.cylPoint p.1 θ p.2
      allPositive [[]] ((referenceSecants s).eval (referenceInputs s w (B.strain.eval B.chart y) ε σ y seed))) :
    ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ, ∀ u : Space,
      let y := CellCert.CellAnalysis.cylPoint p.1 θ p.2
      inner ℝ (strainOf D.given σ y u) u ≤ B.strain.eval B.chart y * ‖u‖ ^ 2 := by
  intro p hp σ θ u y
  apply strain_of_secants D.given σ y step_pos (bound_nonneg p hp θ) _ u
  intro seed ε he
  have h : allPositive [[]]
      ((referenceSecants s).eval (referenceInputs s w (B.strain.eval B.chart y) ε σ y seed)) :=
    checks p hp σ θ seed ε he
  rw [referenceSecants_eval] at h
  simpa only [given_eq, y] using h

end
end AlpogeBuckmaster.Translation.FarFieldStrain
