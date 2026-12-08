import PaperDefinitions

namespace AlpogeBuckmaster.Translation.TreeCandidate
open Breakdown Breakdown.CertCell MeasureTheory
open scoped ENNReal
noncomputable section

private theorem weakGradient_zero : IsWeakGradient (fun _ => 0) (fun _ => 0) := by
  refine ⟨locallyIntegrable_const (0 : Space), locallyIntegrable_const (0 : Space →L[ℝ] Space), ?_⟩
  intro φ _ i
  simp

private theorem perturbation_zero (Γ : Set Symmetry) (P : ℝ) : IsPerturbation Γ P 0 0 0 0 where
  measurable_velocity := aestronglyMeasurable_const
  measurable_gradient := aestronglyMeasurable_const
  measurable_secondDeriv := aestronglyMeasurable_const
  measurable_derivative := aestronglyMeasurable_const
  periodic_velocity := fun _ _ => rfl
  periodic_gradient := fun _ _ => rfl
  periodic_secondDeriv := fun _ _ => rfl
  periodic_derivative := fun _ _ => rfl
  weak_gradient := ae_of_all _ fun _ => weakGradient_zero
  weak_secondDeriv := ae_of_all _ fun _ _ => by
    simpa using weakGradient_zero
  divergence_free := ae_of_all _ fun _ => ae_of_all _ fun _ => by simp
  sixth_power := ae_of_all _ fun _ => by simp
  gradient_finite := by simp [periodLIntegral, matSq]
  sumSecondPartials_finite := by simp [periodLIntegral, secondDerivTrace]
  derivative_finite := by simp [periodLIntegral]
  transport := by intros; simp
  invariant := fun _ _ => ae_of_all _ fun _ => by simp

private theorem axialRot_zero (φ : ℝ) : axialRot φ 0 = 0 := by simp [axialRot]

private theorem formPos_zero (D : CellLayerData k C nE nM) (q : Fin k → ℝ) :
    D.formPos q 0 0 0 = 0 := by
  simp [CellLayerData.formPos, CellLayerData.labelDensity, CellLayerData.stretchPosMean,
    PieceWeights.modeTerm, PieceWeights.modeDensity, modeVel, modeGrad, modeSecondDeriv,
    modeAverage, axialRot_zero, cnormSq, curlOfGrad, curlGradOfSecondDeriv,
    CoerciveWeak.stretchFormWith, curlVec]

/-- The unperturbed tuple supplies the tree's base point independently of the cell data. -/
def basePoint (D : CellLayerData k C nE nM) (q : Fin k → ℝ) :
    AdmissibleTuple D D.coercivity q where
  v := 0
  G := 0
  H := 0
  g := 0
  κ := 0
  F := 0
  perturbation := perturbation_zero _ _
  right_measurable := aestronglyMeasurable_const
  right_periodic := fun _ _ => rfl
  right_finite := by simp [periodLIntegral]
  right_side := by intros φ _; simp [matInner]
  pos_finite := by rw [formPos_zero]; exact ENNReal.zero_lt_top

end
end AlpogeBuckmaster.Translation.TreeCandidate
