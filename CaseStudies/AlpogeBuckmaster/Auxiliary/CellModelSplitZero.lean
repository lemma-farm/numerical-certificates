import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellModelSplit
open Breakdown Breakdown.CertCell Breakdown.CertCell.CellCalculus MeasureTheory
open Breakdown.CellCert.CellAnalysis (CellBox cylPoint)

/-- The identically zero high field. -/
def zeroHigh : CellModelHigh where
  velocity := fun _ _ => 0
  vorticity := fun _ _ => 0
  strain := fun _ _ => 0
  vorticityGrad := fun _ _ => 0

/-- The identically zero long field with zero error bounds at the chosen cut. -/
def zeroLong (cut : ℕ) : CellModelLong where
  velocity := fun _ _ => 0
  vorticity := fun _ _ => 0
  strain := fun _ _ => 0
  vorticityGrad := fun _ _ => 0
  cut := cut
  errVelocity := 0
  errVorticity := 0
  errStrain := 0
  errVorticityGrad := 0

private theorem labelVel_zero (m : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) (a : Fin 3) :
    labelVel m ι (fun _ _ => 0) p a = 0 := by
  simp [labelVel, modeVel, modeAverage, axialRot]

private theorem labelGrad_zero (m : ℕ) (ι : ℤ × ℤ) (p : ℝ × ℝ) (a b : Fin 3) :
    labelGrad m ι (fun _ _ => 0) p (a, b) = 0 := by
  simp [labelGrad, modeGrad, modeAverage, axialRot]

private theorem zero_part {β : Type*} [NormedAddCommGroup β]
    {solid : Set Space} {full model : ℝ → Space → β} {high bound : ℝ}
    (hh : 0 ≤ high) (hr : ∀ σ, ∀ y ∈ solid, ‖full σ y - model σ y‖ ≤ bound) :
    IsSplitPart solid full model (fun _ _ => 0) (fun _ _ => 0) high 0 bound :=
  ⟨fun _ _ _ => by simpa only [norm_zero] using hh,
    fun _ _ _ => by simp,
    fun σ y hy => by simpa only [sub_zero] using hr σ y hy⟩

/-- Direct residual bounds give a paper model split with both tail fields zero. -/
theorem of_zero_tails {count : ℕ} (box : Fin count → CellBox) (m : ℕ) (K : Fin count)
    (deg cut : ℕ) (W : ℝ → Space → Space)
    (HW : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (model : ModelPolys count) (err : ModelErrors)
    (velocity : ∀ σ, ∀ y ∈ ownSolid box K, ‖W σ y - model.velocity.field box m σ y‖ ≤ err.velocity)
    (vorticity : ∀ σ, ∀ y ∈ ownSolid box K,
      ‖vorticityOf W σ y - model.vorticity.field box m σ y‖ ≤ err.vorticity)
    (strain : ∀ σ, ∀ y ∈ ownSolid box K,
      ‖strainOf W σ y - model.strain.field box m σ y‖ ≤ err.strain)
    (vorticityGrad : ∀ᵐ p : ℝ × ℝ, ∀ σ θ : ℝ, cylPoint p.1 θ p.2 ∈ ownSolid box K →
      ‖vorticityGradOf HW σ (cylPoint p.1 θ p.2) -
        model.vorticityGrad.field box m σ (cylPoint p.1 θ p.2)‖ ≤ err.vorticityGrad)
    (closed : model.velocity.IsConjugateClosed box ∧ model.vorticity.IsConjugateClosed box ∧
      model.strain.IsConjugateClosed box ∧ model.vorticityGrad.IsConjugateClosed box)
    (nonneg : 0 ≤ err.velocity ∧ 0 ≤ err.vorticity ∧ 0 ≤ err.strain ∧ 0 ≤ err.vorticityGrad ∧
      0 ≤ err.velocityHigh ∧ 0 ≤ err.vorticityHigh ∧ 0 ≤ err.strainHigh ∧ 0 ≤ err.vorticityGradHigh) :
    IsCellModelSplit box m K deg W HW model err zeroHigh (zeroLong cut) := by
  obtain ⟨hvel, hvort, hstrain, hgrad, hvelHigh, hvortHigh, hstrainHigh, hgradHigh⟩ := nonneg
  refine
    { velocity := zero_part hvelHigh velocity
      vorticity := zero_part hvortHigh vorticity
      strain := zero_part hstrainHigh strain
      vorticityGrad := ⟨fun _ _ _ => by simpa only [zeroHigh, norm_zero] using hgradHigh,
        fun _ _ _ => by simp [zeroLong], by simpa only [zeroHigh, zeroLong, sub_zero] using vorticityGrad⟩
      long_modes := ?_
      long_regular := ⟨continuousOn_const, continuousOn_const,
        aestronglyMeasurable_const, aestronglyMeasurable_const⟩
      long_symmetric := fun _ _ => by simp [zeroLong]
      long_nonneg := by simp [zeroLong]
      velocity_orthogonal := by simp [IsVecOrthogonal, velAt, zeroHigh, labelVel_zero]
      vorticity_orthogonal := by simp [IsVecOrthogonal, velAt, zeroHigh, labelVel_zero]
      strain_orthogonal := by simp [IsMatOrthogonal, gradAt, zeroHigh, labelGrad_zero]
      vorticityGrad_orthogonal := by simp [IsMatOrthogonal, gradAt, zeroHigh, labelGrad_zero]
      high_symmetric := fun _ _ => by simp [zeroHigh]
      high_measurable := ⟨aestronglyMeasurable_const, aestronglyMeasurable_const,
        aestronglyMeasurable_const, aestronglyMeasurable_const⟩
      model_conj_closed := closed
      errors_nonneg := ⟨hvel, hvort, hstrain, hgrad, hvelHigh, hvortHigh, hstrainHigh, hgradHigh⟩ }
  intro ι _ p
  simp [zeroLong, labelVel_zero, labelGrad_zero]

end AlpogeBuckmaster.Translation.CellModelSplit
