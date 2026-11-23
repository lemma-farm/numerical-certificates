import Translation.PotentialFlux
import Translation.PotentialFluxDifferentiable
import Translation.AdjointDefectMatrixSecants

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory Filter
open ShiftEnclosure (vectorTensor)
open PotentialEvaluation (fluxField fluxField_eval fluxMap_joint_ae_differentiable)
open scoped Topology

noncomputable section

def centreFluxField (s : PotentialEntry.Layout P n k) (j : Fin k) : TensorMap [P,R0,Vec 3] [Mat 3 3] :=
  fluxField (s.seriesChart j) (s.series j)

theorem centreFluxField_eval (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (m : ℕ) (j : Fin k) (hj : j ∈ s.active) (σ : ℝ) (y : Space) :
    let e := PotentialEntry.decode s w.val m
    (centreFluxField s j).eval (fieldPoint w.val σ y) =
      .cons (matrixTensor (((e.series j).toPotentialData (e.params j)).flux σ y)) .nil :=
  fluxField_eval (s.seriesChart j) (s.series j) (PotentialEntry.seriesWitness s w j hj) σ y

def centreFluxDivergence (s : PotentialEntry.Layout P n k) (j : Fin k) :
    TensorMap (SecantQuery P) [Vec 3] :=
  matrixDivergenceSecant (centreFluxField s j)

/-- The raw finite differences converge to the paper's flux divergence at
almost every physical point of each time slice. -/
theorem centreFluxDivergence_ae_tendsto (s : PotentialEntry.Layout P n k) (w : (PotentialEntry.certificate s).witness)
    (m : ℕ) (j : Fin k) (hj : j ∈ s.active) :
    let e := PotentialEntry.decode s w.val m
    ∀ᵐ y : Space ∂volume, ∀ σ,
      Tendsto (fun h => WithLp.toLp 2 (fun i : Fin 3 =>
        ((centreFluxDivergence s j).eval (secantQuery w.val σ y h)).get .here (vecCoord i)))
        (𝓝[>] (0 : ℝ)) (𝓝 (matrixDivergence (((e.series j).toPotentialData (e.params j)).flux σ) y)) := by
  intro e
  have hP : Breakdown.CertCell.GivenShape.IsShapeParams (e.params j) :=
    ProfileField.shapeParams_valid _ _ (PotentialEntry.chartWitness s w j hj)
  have hdiff : ∀ᵐ y : Space ∂volume, ∀ σ,
      DifferentiableAt ℝ (((e.series j).toPotentialData (e.params j)).flux σ) y :=
    fluxMap_joint_ae_differentiable (e.params j) (e.series j) hP
  filter_upwards [hdiff] with y hy σ
  let F := ((e.series j).toPotentialData (e.params j)).flux σ
  have eval (h : ℝ) : ((centreFluxDivergence s j).eval (secantQuery w.val σ y h)) =
      .cons (vectorTensor (matrixDivergenceDifference F y h)) .nil :=
    matrixDivergenceSecant_eval (centreFluxField s j) w.val σ F y h
      (centreFluxField_eval s w m j hj σ)
  simp_rw [eval]
  exact matrixDivergenceDifference_tendsto F y (hy σ)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
