import Translation.CartesianPhaseJet

namespace AlpogeBuckmaster.Translation.ProfileKey
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape PressureShape
open Filter
open scoped Topology
open private plane unitPlane plane_ne_zero phase_factor space_ne_zero radialTimeCharacter
  from Translation.PressureEvaluation
open private line line_hasDerivAt alongLine from Translation.PressureEvaluationDifferential
open private phaseLine line_zero radialChartLine from Translation.PressureEvaluationGeometry
noncomputable section

private theorem plane_contDiff : ContDiff ℝ 2 plane := by
  unfold plane
  have coord (i : Fin 3) : ContDiff ℝ 2 (fun z : Space => (z i : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (coord 0).add ((coord 1).mul contDiff_const)

private theorem contDiffAt_zpow {F : Space → ℂ} {y : Space}
    (hF : ContDiffAt ℝ 2 F y) (hn : F y ≠ 0) (m : ℤ) :
    ContDiffAt ℝ 2 (fun z => F z ^ m) y := by
  cases m with
  | ofNat n => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hF.pow n
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (hF.pow (n+1)).inv (pow_ne_zero _ hn)

/-- Away from the axis the integer character removes the principal angle cut,
so regularity of the radial phase gives Cartesian regularity of the whole phase. -/
theorem keyPhase_contDiffAt (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y : Space)
    (hphase : ContDiffAt ℝ 2 P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    ContDiffAt ℝ 2 (keyPhase P κ σ) y := by
  have hn := plane_ne_zero offAxis
  have nr : (‖plane y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have hpl := plane_contDiff.contDiffAt (x := y)
  have unit : ContDiffAt ℝ 2 unitPlane y := by
    have dn : ContDiffAt ℝ 2 (fun z => (‖plane z‖ : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (hpl.norm ℂ hn)
    change ContDiffAt ℝ 2 (fun z => plane z / (‖plane z‖ : ℂ)) y
    simp only [div_eq_mul_inv]
    exact hpl.mul (dn.inv nr)
  have angular := contDiffAt_zpow unit (div_ne_zero hn nr) (labelAzimuth P.azimuthOrder κ.label)
  have radial : ContDiffAt ℝ 2 (fun z : Space => ‖z‖^2) y := contDiffAt_id.norm_sq ℝ
  have realPhase := (contDiffAt_const (c := 2*Real.pi*(labelTime κ.label : ℝ)*σ)).add
    (contDiffAt_const.mul (hphase.comp y radial) :
      ContDiffAt ℝ 2 (fun z : Space => (κ.phaseIndex : ℝ) * P.radialPhase (‖z‖^2)) y)
  have time : ContDiffAt ℝ 2 (radialTimeCharacter P κ σ) y :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp y realPhase).mul contDiffAt_const).cexp
  apply (angular.mul time).congr_of_eventuallyEq
  have near : {z : ℂ | z ≠ 0} ∈ 𝓝 (plane y) :=
    isClosed_singleton.isOpen_compl.mem_nhds hn
  exact (hpl.continuousAt.tendsto.eventually near).mono (fun z hz => phase_factor P κ σ z hz)

private theorem eventually_offAxis {y : Space} (h : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    ∀ᶠ z in 𝓝 y, z 0 ≠ 0 ∨ z 1 ≠ 0 := by
  rcases h with h | h
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous.continuousAt.eventually_ne
      h).mono (fun _ => Or.inl)
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.continuousAt.eventually_ne
      h).mono (fun _ => Or.inr)

private theorem eventually_phase_diff {P : ShapeParams} {y : Space}
    (hphase : ContDiffAt ℝ 2 P.radialPhase (‖y‖^2)) :
    ∀ᶠ z : Space in 𝓝 y, DifferentiableAt ℝ P.radialPhase (‖z‖^2) := by
  obtain ⟨u,hu,hs⟩ := hphase.contDiffOn (le_refl _) (by norm_num)
  obtain ⟨U,hU,openU,yU⟩ := mem_nhds_iff.mp hu
  have r : ContDiffAt ℝ 2 (fun z : Space => ‖z‖^2) y := contDiffAt_id.norm_sq ℝ
  exact (r.continuousAt.tendsto.eventually (openU.mem_nhds yU)).mono
    (fun z hz => ((hs.mono hU).contDiffAt (openU.mem_nhds hz)).differentiableAt (by norm_num))

def logRadiusDirectional (y w : Space) : ℝ := inner ℝ y w / ‖y‖^2

def logRadiusMixed (y v w : Space) : ℝ :=
  inner ℝ v w / ‖y‖^2 - 2 * inner ℝ y v * inner ℝ y w / ‖y‖^4

theorem hasDerivAt_logRadiusDirectional_line (y v w : Space) (hy : y ≠ 0) :
    HasDerivAt (fun a => logRadiusDirectional (line y v a) w) (logRadiusMixed y v w) 0 := by
  have hinner := (line_hasDerivAt y v).inner ℝ (hasDerivAt_const (0 : ℝ) w)
  have hnorm := (line_hasDerivAt y v).norm_sq
  have hn : ‖line y v 0‖^2 ≠ 0 := by rw [line_zero]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hy)
  have h := hinner.div hnorm hn
  simp only [line_zero, inner_zero_right, zero_add] at h
  convert h using 1
  · rfl
  · unfold logRadiusMixed
    have nonzero := norm_ne_zero_iff.mpr hy
    field_simp

def phaseRateDirectional (P : ShapeParams) (κ : FieldKey) (y w : Space) : ℝ :=
  (labelAzimuth P.azimuthOrder κ.label : ℝ) * angularDirectional y w +
    ((κ.phaseIndex : ℝ) * phaseSlope P (chartCoord P y)) * logRadiusDirectional y w

/-- Differentiate the phase using the Cartesian azimuthal and radial logarithmic rates. -/
theorem fderiv_keyPhase_rate (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y w : Space)
    (hL : 0 < P.chartLength) (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    fderiv ℝ (keyPhase P κ σ) y w =
      keyPhase P κ σ y * (Complex.I * (phaseRateDirectional P κ y w : ℂ)) := by
  rw [fderiv_keyPhase_apply _ _ _ _ _ hphase offAxis,
    phaseDirectional_cartesian _ _ _ _ _ hL offAxis]
  unfold phaseRateDirectional logRadiusDirectional
  push_cast
  ring

/-- A differentiable slope on the chart gives the mixed Cartesian phase
derivative once the angular rate has been differentiated. -/
theorem fderiv_keyPhase_mixed_rate (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v w : Space)
    (slopeT angleMixed : ℝ)
    (hL : 0 < P.chartLength) (hphase : ContDiffAt ℝ 2 P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (hSlope : HasDerivAt (fun t => (κ.phaseIndex : ℝ) * phaseSlope P t) slopeT (chartCoord P y))
    (hAngle : HasDerivAt (fun a => angularDirectional (line y v a) w) angleMixed 0) :
    fderiv ℝ (fun z => fderiv ℝ (keyPhase P κ σ) z w) y v =
      keyPhase P κ σ y * (Complex.I * (
        ((labelAzimuth P.azimuthOrder κ.label : ℝ) * angleMixed +
          ((κ.phaseIndex : ℝ) * phaseSlope P (chartCoord P y)) * logRadiusMixed y v w +
          slopeT * radialChartDirectional P y v * logRadiusDirectional y w : ℝ) : ℂ) -
        (phaseRateDirectional P κ y v : ℂ) * (phaseRateDirectional P κ y w : ℂ)) := by
  have hy := space_ne_zero offAxis
  have hs := hSlope.comp_of_eq 0 (radialChartLine P y v hL hy) (by rw [line_zero])
  have hr := hs.mul (hasDerivAt_logRadiusDirectional_line y v w hy)
  let rateMixed := (labelAzimuth P.azimuthOrder κ.label : ℝ) * angleMixed +
    ((κ.phaseIndex : ℝ) * phaseSlope P (chartCoord P y)) * logRadiusMixed y v w +
    slopeT * radialChartDirectional P y v * logRadiusDirectional y w
  have hrate : HasDerivAt (fun a => phaseRateDirectional P κ (line y v a) w) rateMixed 0 := by
    have derivative := (hAngle.const_mul (labelAzimuth P.azimuthOrder κ.label : ℝ)).add hr
    simp only [Function.comp_apply,line_zero] at derivative
    convert derivative using 1
    · rfl
    · unfold rateMixed
      ring
  have hC := keyPhase_contDiffAt P κ σ y hphase offAxis
  have hK := alongLine (hC.differentiableAt (by norm_num)) v
  rw [fderiv_keyPhase_rate _ _ _ _ _ hL (hphase.differentiableAt (by norm_num)) offAxis] at hK
  have prod := hK.mul ((hrate.ofReal_comp).const_mul Complex.I)
  simp only [line_zero] at prod
  have eq : (fun a => fderiv ℝ (keyPhase P κ σ) (line y v a) w) =ᶠ[𝓝 0]
      (fun a => keyPhase P κ σ (line y v a) *
        (Complex.I * (phaseRateDirectional P κ (line y v a) w : ℂ))) := by
    have near := (line_hasDerivAt y v).continuousAt.tendsto
    rw [line_zero] at near
    filter_upwards [near.eventually (eventually_offAxis offAxis),
      near.eventually (eventually_phase_diff hphase)] with a ha hd
    exact fderiv_keyPhase_rate _ _ _ _ _ hL hd ha
  have hdiff : DifferentiableAt ℝ (fun z => fderiv ℝ (keyPhase P κ σ) z w) y :=
    (ContinuousLinearMap.apply ℝ ℂ w).differentiableAt.comp y
      ((hC.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))
  rw [(alongLine hdiff v).unique (prod.congr_of_eventuallyEq eq)]
  change keyPhase P κ σ y * (Complex.I * (phaseRateDirectional P κ y v : ℂ)) *
      (Complex.I * (phaseRateDirectional P κ y w : ℂ)) +
      keyPhase P κ σ y * (Complex.I * (rateMixed : ℂ)) =
        keyPhase P κ σ y * (Complex.I * (rateMixed : ℂ) -
          (phaseRateDirectional P κ y v : ℂ) * (phaseRateDirectional P κ y w : ℂ))
  generalize keyPhase P κ σ y = z
  generalize (phaseRateDirectional P κ y v : ℂ) = a
  generalize (phaseRateDirectional P κ y w : ℂ) = b
  generalize (rateMixed : ℂ) = c
  calc
    _ = z * ((Complex.I * Complex.I) * (a*b) + Complex.I*c) := by ring
    _ = _ := by rw [Complex.I_mul_I]; ring

end
end AlpogeBuckmaster.Translation.ProfileKey
