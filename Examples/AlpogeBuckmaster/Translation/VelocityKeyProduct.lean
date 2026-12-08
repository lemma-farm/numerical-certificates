import Translation.VelocityFrameHessian

namespace AlpogeBuckmaster.Translation.VelocityProduct

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio radialVec polarVecQ azimVecQ)
open scoped ContDiff

noncomputable section

def reducedField (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (j : Fin 3) (z : Space) : ℂ :=
  reducedComps P κ A (chartCoord P z) (heightRatio z) j

private theorem keyVector_eq (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (z : Space)
    (i : Fin 3) : keyVector P κ A σ z i = keyPhase P κ σ z *
      ∑ j : Fin 3, (VelocityChart.frame z i j : ℂ) * reducedField P κ A j z := by
  simp only [keyVector, Fin.sum_univ_three, VelocityChart.frame, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, reducedField]
  change keyPhase P κ σ z * (_ * (radialVec z i : ℂ) +
    _ * (polarVecQ z i : ℂ) + _ * (azimVecQ z i : ℂ)) =
    keyPhase P κ σ z * ((radialVec z i : ℂ) * _ + (polarVecQ z i : ℂ) * _ +
      (azimVecQ z i : ℂ) * _)
  ring

private theorem frame_complex_contDiffAt (y : Space) (hy : y ≠ 0) (i j : Fin 3) :
    ContDiffAt ℝ 2 (fun z => (VelocityChart.frame z i j : ℂ)) y :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp y (VelocityChart.frame_contDiffAt y hy i j)

private theorem reduced_contraction_contDiffAt (P : ShapeParams) (κ : FieldKey) (A : KeyAmp)
    (y : Space) (hy : y ≠ 0) (g : ∀ j, ContDiffAt ℝ 2 (reducedField P κ A j) y) (i : Fin 3) :
    ContDiffAt ℝ 2
      (fun z => ∑ j : Fin 3, (VelocityChart.frame z i j : ℂ) * reducedField P κ A j z) y :=
  ContDiffAt.sum fun j _ => (frame_complex_contDiffAt y hy i j).mul (g j)

theorem keyVector_contDiffAt (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (y : Space)
    (hy : y ≠ 0) (p : ContDiffAt ℝ 2 (keyPhase P κ σ) y)
    (g : ∀ j, ContDiffAt ℝ 2 (reducedField P κ A j) y) :
    ContDiffAt ℝ 2 (keyVector P κ A σ) y := by
  apply contDiffAt_pi'
  intro i
  simp_rw [keyVector_eq]
  exact p.mul (reduced_contraction_contDiffAt P κ A y hy g i)

/-- The product rule gives the actual key Jacobian and Hessian coordinate
from the phase, frame and reduced-vector jets at the same Cartesian point. -/
theorem keyVector_jet (P : ShapeParams) (κ : FieldKey) (A : KeyAmp) (σ : ℝ) (y v w : Space)
    (hy : y ≠ 0) (p : ContDiffAt ℝ 2 (keyPhase P κ σ) y)
    (g : ∀ j, ContDiffAt ℝ 2 (reducedField P κ A j) y) (i : Fin 3) :
    (Jet.atPoint (keyPhase P κ σ) y v w).mul
      (Jet.sum Finset.univ (fun j =>
        (Jet.atPoint (fun z => VelocityChart.frame z i j) y v w).ofReal.mul
          (Jet.atPoint (reducedField P κ A j) y v w))) =
      ⟨keyVector P κ A σ y i, fderiv ℝ (keyVector P κ A σ) y v i,
        fderiv ℝ (keyVector P κ A σ) y w i, keyHess P κ A σ y v w i⟩ := by
  have hd := frame_complex_contDiffAt y hy
  have sum_diff := reduced_contraction_contDiffAt P κ A y hy g
  have hf := keyVector_contDiffAt P κ A σ y hy p g
  have eq : (fun z => keyVector P κ A σ z i) = fun z => keyPhase P κ σ z *
      ∑ j : Fin 3, (VelocityChart.frame z i j : ℂ) * reducedField P κ A j z :=
    funext fun z => keyVector_eq P κ A σ z i
  have hs := Jet.atPoint_components (keyVector P κ A σ) hf v w i
  rw [eq, Jet.atPoint_mul p (sum_diff i),
    Jet.atPoint_sum Finset.univ (fun j _ => (hd i j).mul (g j))] at hs
  simpa only [Jet.atPoint_mul (hd i _) (g _),
    Jet.atPoint_ofReal (VelocityChart.frame_contDiffAt y hy i _), keyHess] using hs

end
end AlpogeBuckmaster.Translation.VelocityProduct
