import Certificate.AdjointDefectCentreSample
import Translation.AdjointDefectCentreCoordinates
import Translation.AdjointDefectCentrePotentials
import Translation.AdjointDefectCentrePotentialSmooth
import Translation.AdjointDefectCentreSecants
import Translation.AdjointDefectDualLimit
import Translation.AdjointDefectPotentialFlux

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields Breakdown Breakdown.AdjointDefect
open Breakdown.PotentialShape MeasureTheory Filter
open ShiftEnclosure (vectorTensor)
open private baseQuery potentialQuery from Certificate.AdjointDefectCentreSample
open private vec_tuple from Translation.AdjointDefectCentreCoordinates
open scoped ContDiff Topology

noncomputable section
set_option maxHeartbeats 1400000

private theorem centreSample_limit_at (s : PotentialEntry.Layout P n k)
    (w : (PotentialEntry.certificate s).witness) (m : ℕ) (j : Fin k) (hj : j ∈ s.active)
    (rows : Fin k → AdjointDefectEntry k) (weight : ℝ) (q : Fin k → ℝ) (σ : ℝ) (y : Space)
    (wgt : TensorMap (CentreQuery P k) [R0]) (tr lapZ gen : TensorMap (CentreQuery P k) [V3]) :
    let x := sampleArgs w.val q σ y
    let e := PotentialEntry.decode s w.val m
    let r := PotentialEntry.withPotentials e rows j
    DifferentiableAt ℝ (fun z => fderiv ℝ (r.field σ) z) y →
    (∀ l, DifferentiableAt ℝ (fun z => fderiv ℝ (r.pins.generator l σ) z) y) →
    DifferentiableAt ℝ (r.centrePotential.pressure σ) y →
    ContDiffAt ℝ 2 (r.centrePotential.theta σ) y →
    ContDiffAt ℝ 2 (r.centrePotential.phi σ) y →
    DifferentiableAt ℝ (r.centrePotential.flux σ) y →
    wgt.eval x = .cons (fun _ => weight) .nil →
    tr.eval x = .cons (vectorTensor (r.centreResidual q σ y)) .nil →
    lapZ.eval x = .cons (vectorTensor (secondDerivTrace (secondDeriv (r.field σ) y))) .nil →
    gen.eval x = .cons (vectorTensor
      (∑ l, r.pinCoef l • generatorDiv (secondDeriv (r.pins.generator l σ) y))) .nil →
    Tendsto (radialSecantSample (centreRemainderSecant s j wgt tr lapZ gen) w.val q σ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (remainderField weight (r.centreResidual q) r.pinFlux r.centrePotential σ y)) := by
  intro x e r dz dg dp dθ dφ df hw ht hz hg
  let p := r.centrePotential
  let T := r.centreResidual q σ y
  let L := secondDerivTrace (secondDeriv (r.field σ) y)
  let G := ∑ l, r.pinCoef l • generatorDiv (secondDeriv (r.pins.generator l σ) y)
  let pr := pressureGradientDifference (p.pressure σ) y
  let θ := laplacianDifference (p.theta σ) y
  let φ := laplacianDifference (p.phi σ) y
  let div := matrixDivergenceDifference (p.flux σ) y
  have eval (h : ℝ) :
      (centreRemainderSecant s j wgt tr lapZ gen).eval (radialSecantArgs w.val q σ y h) =
        .cons (vectorTensor (T-L+G+pr h+θ h+weight • φ h-div h)) .nil := by
    have base : (baseQuery P k).eval (radialSecantArgs w.val q σ y h) = x := rfl
    have cut : (potentialQuery P k).eval (radialSecantArgs w.val q σ y h) = secantQuery w.val σ y h := rfl
    have pressure := pressureGradientSecant_eval (pressureField s j) w.val σ (p.pressure σ) y h
      (pressureField_eval s w m j hj σ)
    let pol := s.series j
    let chart := s.seriesChart j
    let vw := PotentialEntry.seriesWitness s w j hj
    let thetaMap := PotentialEvaluation.vectorPotential chart pol PotentialSeries.KeyLayout.theta
    let phiMap := PotentialEvaluation.vectorPotential chart pol PotentialSeries.KeyLayout.phi
    have theta_eq (z : Space) : thetaMap.eval (fieldPoint w.val σ z) =
        .cons (vectorTensor (p.theta σ z)) .nil := by
      apply vec_tuple
      exact PotentialEvaluation.theta_eval chart pol vw σ z
    have phi_eq (z : Space) : phiMap.eval (fieldPoint w.val σ z) =
        .cons (vectorTensor (p.phi σ z)) .nil := by
      apply vec_tuple
      exact PotentialEvaluation.phi_eval chart pol vw σ z
    have theta := laplacianSecant_eval thetaMap w.val σ (p.theta σ) y h theta_eq
    have phi := laplacianSecant_eval phiMap w.val σ (p.phi σ) y h phi_eq
    have flux := matrixDivergenceSecant_eval (centreFluxField s j) w.val σ (p.flux σ) y h
      (centreFluxField_eval s w m j hj σ)
    simp only [centreRemainderSecant, centreVector, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
      base, cut, hw, ht, hz, hg]
    let a := secantQuery w.val σ y h
    change centreRemainder.eval
      ((.cons (fun _ => weight) (.cons (vectorTensor T) (.cons (vectorTensor L)
        (.cons (vectorTensor G) .nil))) : Tuple Tensor [R0,V3,V3,V3]).append
        ((((pressureGradientSecant (pressureField s j)).eval a).append
          ((laplacianSecant thetaMap).eval a)).append
          (((laplacianSecant phiMap).eval a).append
            ((matrixDivergenceSecant (centreFluxField s j)).eval a)))) = _
    rw [pressure, theta, phi, flux]
    exact centreRemainder_eval _ _ _ _ _ _ _ _
  have form (h : ℝ) : radialSecantSample (centreRemainderSecant s j wgt tr lapZ gen) w.val q σ y h =
      T-L+G+pr h+θ h+weight • φ h-div h := by
    unfold radialSecantSample
    rw [eval]
    rfl
  rw [funext form]
  have pressureLim := pressureGradientDifference_tendsto (p.pressure σ) y dp
  have thetaLim := laplacianDifference_tendsto (p.theta σ) y dθ
  have phiLim := laplacianDifference_tendsto (p.phi σ) y dφ
  have fluxLim := matrixDivergenceDifference_tendsto (p.flux σ) y df
  have baseLim : Tendsto (fun _ : ℝ => T-L+G) (𝓝[>] (0 : ℝ)) (𝓝 (T-L+G)) := tendsto_const_nhds
  have weightLim : Tendsto (fun _ : ℝ => weight) (𝓝[>] (0 : ℝ)) (𝓝 weight) := tendsto_const_nhds
  have target : T-L+G+gradientAt (p.pressure σ) y+
      secondDerivTrace (secondDeriv (p.theta σ) y)+
      weight • secondDerivTrace (secondDeriv (p.phi σ) y)-matrixDivergence (p.flux σ) y =
        remainderField weight (r.centreResidual q) r.pinFlux p σ y := by
    unfold remainderField
    rw [pinFlux_divergence r σ y dz dg]
    dsimp only [T,L,G]
    abel
  change Tendsto (fun h => T-L+G+pr h+θ h+weight • φ h-div h) _ (𝓝 (remainderField weight _ _ p σ y))
  rw [← target]
  exact (((baseLim.add pressureLim).add thetaLim).add (weightLim.smul phiLim)).sub fluxLim

/-- The packed centre remainder converges to the paper's physical field on a
common full-measure spatial set valid for every time. -/
theorem centre_ae_tendsto (s : PotentialEntry.Layout P n k)
    (pw : (PotentialEntry.certificate s).witness) (m : ℕ) (j : Fin k) (hj : j ∈ s.active)
    (rows : Fin k → AdjointDefectEntry k) (weight : ℝ) (q : Fin k → ℝ)
    (wgt : TensorMap (CentreQuery P k) [R0]) (tr lapZ gen : TensorMap (CentreQuery P k) [V3]) :
    let e := PotentialEntry.decode s pw.val m
    let r := PotentialEntry.withPotentials e rows j
    (∀ᵐ y : Space ∂volume, ∀ σ, DifferentiableAt ℝ (fun z => fderiv ℝ (r.field σ) z) y ∧
      (∀ l, DifferentiableAt ℝ (fun z => fderiv ℝ (r.pins.generator l σ) z) y) ∧
      wgt.eval (sampleArgs pw.val q σ y) = .cons (fun _ => weight) .nil ∧
      tr.eval (sampleArgs pw.val q σ y) = .cons (vectorTensor (r.centreResidual q σ y)) .nil ∧
      lapZ.eval (sampleArgs pw.val q σ y) =
        .cons (vectorTensor (secondDerivTrace (secondDeriv (r.field σ) y))) .nil ∧
      gen.eval (sampleArgs pw.val q σ y) = .cons (vectorTensor
        (∑ l, r.pinCoef l • generatorDiv (secondDeriv (r.pins.generator l σ) y))) .nil) →
    ∀ᵐ y : Space ∂volume, ∀ σ, Tendsto
      (radialSecantSample (centreRemainderSecant s j wgt tr lapZ gen) pw.val q σ y)
      (𝓝[>] (0 : ℝ)) (𝓝 (remainderField weight (r.centreResidual q) r.pinFlux r.centrePotential σ y)) := by
  intro e r eqField
  let Pe := e.params j
  let S := e.series j
  have valid : Breakdown.CertCell.GivenShape.IsShapeParams Pe :=
    ProfileField.shapeParams_valid _ _ (PotentialEntry.chartWitness s pw j hj)
  have p := PotentialEvaluation.pressureValue_ae_contDiffAt Pe S valid
  have θ := PotentialEvaluation.vectorPotential_ae_contDiffAt Pe S PotKeyData.theta valid
  have φ := PotentialEvaluation.vectorPotential_ae_contDiffAt Pe S PotKeyData.phi valid
  have f := PotentialEvaluation.fluxMap_joint_ae_differentiable Pe S valid
  filter_upwards [eqField,p,θ,φ,f] with y eqY hp hθ hφ hf σ
  obtain ⟨dz,dg,hweight,htransport,hlap,hgen⟩ := eqY σ
  exact centreSample_limit_at s pw m j hj rows weight q σ y wgt tr lapZ gen dz dg
    ((hp σ).differentiableAt (by norm_num)) (hθ σ) (hφ σ) (hf σ)
    hweight htransport hlap hgen

/-- The linked row's centre-dual bound follows from finite displaced samples
and the checked radial envelope of that very row. -/
theorem centre_dual_of_radial_checks (s : PotentialEntry.Layout P n k)
    (pw : (PotentialEntry.certificate s).witness) (m : ℕ) (j : Fin k) (hj : j ∈ s.active)
    (rows : Fin k → AdjointDefectEntry k) (weight : ℝ) (q : Fin k → ℝ)
    (wgt : TensorMap (CentreQuery P k) [R0]) (tr lapZ gen : TensorMap (CentreQuery P k) [V3])
    (layout : EnergyLayout P shells k) (w : (energyCertificate layout).witness)
    (same : w.val = pw.val)
    (origin : vectorEntry (read layout.knots w.val) 0 = 0)
    (ordered : ∀ i < shells+1, vectorEntry (read layout.knots w.val) i <
      vectorEntry (read layout.knots w.val) (i+1)) :
    let e := PotentialEntry.decode s pw.val m
    let r := PotentialEntry.withPotentials e rows j
    (∀ᵐ y : Space ∂volume, ∀ σ, DifferentiableAt ℝ (fun z => fderiv ℝ (r.field σ) z) y ∧
      (∀ l, DifferentiableAt ℝ (fun z => fderiv ℝ (r.pins.generator l σ) z) y) ∧
      wgt.eval (sampleArgs w.val q σ y) = .cons (fun _ => weight) .nil ∧
      tr.eval (sampleArgs w.val q σ y) = .cons (vectorTensor (r.centreResidual q σ y)) .nil ∧
      lapZ.eval (sampleArgs w.val q σ y) =
        .cons (vectorTensor (secondDerivTrace (secondDeriv (r.field σ) y))) .nil ∧
      gen.eval (sampleArgs w.val q σ y) = .cons (vectorTensor
        (∑ l, r.pinCoef l • generatorDiv (secondDeriv (r.pins.generator l σ) y))) .nil) →
    (∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ y, ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ ε > 0,
      0 < ((radialSecantMargin layout (centreRemainderSecant s j wgt tr lapZ gen)).eval
        (radialSecantTestArgs w.val q σ y h ε)).get .here (fun i => Fin.elim0 i)) →
    DualBounded (remainderField weight (r.centreResidual q) r.pinFlux r.centrePotential) (2*cap layout w.val) := by
  intro e r eqField tests
  apply dual_of_radial_secant_checks layout w q _ _ origin ordered ?_ tests
  rw [same] at eqField ⊢
  exact centre_ae_tendsto s pw m j hj rows weight q wgt tr lapZ gen eqField

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
