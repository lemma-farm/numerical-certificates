import Auxiliary.FarFieldArguments
import Translation.FarFieldStrain
import Translation.FarFieldVort
import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellAnalysis (cylPoint)
noncomputable section

/-- Exact links from the concrete candidate to the paper fields. The last
two identify the values emitted by the Hessian and zero-mode programs. -/
structure EvaluatorLinks (s : Layout width n c e m) (w : Tensor (CVec width))
    (D : CellLayerData k C e m) : Prop where
  mesh_eq : D.mesh = meshOf s w
  given_eq : D.given = ShiftEnclosure.referenceAt s.shift (shiftTable s w)
  hessian_eq : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ,
    let y := cylPoint p.1 θ p.2
    hessianTable s w σ y = FarFieldVort.hessianTensor (DefectFields.hessian (D.givenHess σ y))
  mean_eq : ∀ p ∈ D.mesh.exterior ∩ halfPlane,
    meanTable s w p = fun x => labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (x 0,x 1)

attribute [local irreducible] TensorMap.eval FarFieldVort.mean FarFieldVort.wave
  FarFieldStrain.referenceSecants FarFieldVort.meanArguments FarFieldVort.waveArguments
  FarFieldStrain.referenceInputs

/-- Recover the exterior inequalities from directional, sign and chart
tests on a common packed candidate, and install its actual mode charges. -/
theorem farFieldConditions_of_witness (s : Layout width n c e m) (w : (certificate s).witness)
    (D : CellLayerData k C e m) (link : EvaluatorLinks s w.val D) :
    FarFieldConditions (withExteriorCharges s w.val D) (decode s w.val) := by
  let B := decode s w.val
  have checks (ε : ℝ) (he : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ D.mesh.exterior ∩ halfPlane)
      (σ θ : ℝ) (seed : Space) (v : Fin 3 → ℂ) (u : Space) :
      Checks s w.val ε (tests ε p σ θ seed v u) :=
    checks_of_witness s w ε he p (link.mesh_eq ▸ hp) σ θ seed v u
  obtain ⟨p₀,hp₀⟩ := exists_exterior D.mesh
  have static := checks 1 zero_lt_one p₀ hp₀ 0 0 0 0 0
  have margins (ε : ℝ) (he : 0 < ε) (p : ℝ × ℝ) (hp : p ∈ D.mesh.exterior ∩ halfPlane) (θ : ℝ) :=
    sign_margins s w.val ε p 0 θ 0 0 0 (checks ε he p hp 0 θ 0 0 0).signs
  have strainSign (p : ℝ × ℝ) (hp : p ∈ D.mesh.exterior ∩ halfPlane) (θ : ℝ) :
      0 ≤ B.strain.eval B.chart (cylPoint p.1 θ p.2) :=
    (nonnegative_iff_positive_slack _).2 fun ε he => (margins ε he p hp θ).1
  have strain : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ, ∀ u : Space,
      inner ℝ (strainOf D.given σ (cylPoint p.1 θ p.2) u) u ≤
        B.strain.eval B.chart (cylPoint p.1 θ p.2) * ‖u‖ ^ 2 := by
    apply FarFieldStrain.strain_enclosed_of_reference s.shift (shiftTable s w.val) D B
      link.given_eq static.step strainSign
    intro p hp σ θ seed ε he y
    have h := (checks ε he p hp σ θ seed 0 0).strain
    rw [TensorMap.pipeMaps_eval, referenceArgs_eval] at h
    exact h
  have mean : ∀ p ∈ D.mesh.exterior ∩ halfPlane,
      opBound (fun a b => labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b))
        (B.meanGrad.eval B.chart (planePoint p)) := by
    intro p hp
    let M (a b : Fin 3) := labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b)
    apply (FarFieldVort.mean_iff_opBound M _).1
    intro v ε he
    have h := (checks ε he p hp 0 0 0 v 0).mean
    rw [TensorMap.pipeMaps_eval, meanArgs_eval, link.mean_eq p hp] at h
    simpa only [FarFieldVort.meanArguments, M] using h
  have wave : ∀ p ∈ D.mesh.exterior ∩ halfPlane, ∀ σ θ : ℝ, ∀ u : Space,
      ‖vorticityGradOf D.givenHess σ (cylPoint p.1 θ p.2) u -
        CellMatField.frameMap θ
          (fun a b => (labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b)).re) u‖ ≤
        B.waveGrad.eval B.chart (cylPoint p.1 θ p.2) * ‖u‖ := by
    intro p hp σ θ u
    let y := cylPoint p.1 θ p.2
    let M (a b : Fin 3) := labelGrad D.azimuthOrder (0,0) (vorticityGradOf D.givenHess) p (a,b)
    apply (FarFieldVort.wave_iff_bound (D.givenHess σ y) M θ u _).1
    intro ε he
    have h := (checks ε he p hp σ θ 0 0 u).wave
    rw [TensorMap.pipeMaps_eval, waveArgs_eval, link.hessian_eq p hp σ θ, link.mean_eq p hp] at h
    simpa only [FarFieldVort.waveArguments, y, M] using h
  exact
    { chart_valid := chart_valid_of_check s.weights w.val 1 static.chart
      strain_enclosed := strain
      mean_enclosed := mean
      wave_enclosed := wave
      charges_eq := fun _ _ _ => ⟨rfl,rfl,rfl⟩
      length_common := fun _ _ _ _ => rfl
      length_pos := fun _ p hp => (margins 1 zero_lt_one p hp 0).2.2.2
      valueSets_nonneg := fun p hp =>
        ⟨(nonnegative_iff_positive_slack _).2 fun ε he => (margins ε he p hp 0).2.1,
         (nonnegative_iff_positive_slack _).2 fun ε he => (margins ε he p hp 0).2.2.1⟩ }

end
end AlpogeBuckmaster.Translation.FarField
