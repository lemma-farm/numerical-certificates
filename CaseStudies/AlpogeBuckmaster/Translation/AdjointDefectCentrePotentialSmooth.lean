import Translation.ReducedJetSmooth
import Translation.CartesianChartHess
import Translation.CartesianPhaseHessAnalytic
import Translation.VelocityChartAE

namespace AlpogeBuckmaster.Translation.PotentialEvaluation

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.PotentialShape
open Breakdown.CellCert.GivenFields (heightRatio weightPoly)
open Filter MeasureTheory
open scoped ContDiff Topology
open private space_ne_zero from Translation.PressureEvaluation
noncomputable section

private theorem scalarPhase_smooth (P : ShapeParams) (κ : FieldKey) (M : ℤ) (σ : ℝ) (y : Space)
    (phase : ContDiffAt ℝ 2 P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    ContDiffAt ℝ 2 (fun z => Complex.exp (((2*Real.pi*(labelTime κ.label : ℝ)*σ +
      (M : ℝ)*pointAngle z + (κ.phaseIndex : ℝ)*P.radialPhase (‖z‖^2) : ℝ) : ℂ)*Complex.I)) y := by
  let Q : ShapeParams := {P with azimuthOrder := 1}
  let a : FieldKey := ⟨(M,0), κ.phaseIndex⟩
  let C : ℂ := Complex.exp (((2*Real.pi*(labelTime κ.label : ℝ)*σ : ℝ) : ℂ)*Complex.I)
  have eq : ∀ z, Complex.exp (((2*Real.pi*(labelTime κ.label : ℝ)*σ +
      (M : ℝ)*pointAngle z + (κ.phaseIndex : ℝ)*P.radialPhase (‖z‖^2) : ℝ) : ℂ)*Complex.I) =
      C * keyPhase Q a 0 z := by
    intro z
    unfold C keyPhase
    simp only [Q,a,labelAzimuth,Int.natCast_one,mul_one,mul_zero,zero_add]
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [eq]
  exact contDiffAt_const.mul (ProfileKey.keyPhase_contDiffAt Q a 0 y phase offAxis)

private theorem polarSquare_pos (y : Space) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    0 < 1 - heightRatio y ^ 2 := by
  have nr : 0 < ‖y‖ := norm_pos_iff.mpr (space_ne_zero offAxis)
  have eq := EuclideanSpace.real_norm_sq_eq y
  rw [Fin.sum_univ_three] at eq
  have h : 0 < y 0^2 + y 1^2 := by
    rcases offAxis with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  change 0 < 1 - (y 2 / ‖y‖)^2
  rw [div_pow, sub_pos, div_lt_iff₀ (pow_pos nr _), one_mul]
  linarith

/-- The Cartesian potential scalar is smooth on each open spline cell off
the axis. Its integer phase removes any cut of the principal angle. -/
theorem potentialScalar_contDiffAt (P : ShapeParams) (S : PotScalar) (κ : FieldKey) (M : ℤ)
    (sine : Bool) (σ : ℝ) (y : Space) (valid : IsShapeParams P)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (interior : VelocityChart.SplineInterior P S.amp.toSpline y) :
    ContDiffAt ℝ 2 (scalarValue P κ M sine S σ) y := by
  have hy := space_ne_zero offAxis
  have ht := ProfileKey.contDiffAt_chartCoord (n := 2) P valid.chartLength_pos hy
  have hx := ProfileKey.contDiffAt_heightRatio (n := 2) hy
  obtain ⟨δ,δpos,phase⟩ := valid.phase.smooth
  have hr : ‖y‖^2 ∈ Set.Ioi (-δ) := by
    change -δ < ‖y‖^2
    linarith only [δpos,sq_nonneg ‖y‖]
  have phase' : ContDiffAt ℝ 2 P.radialPhase (‖y‖^2) :=
    (phase.contDiffAt (Ioi_mem_nhds hr)).of_le (by norm_num)
  have ang := scalarPhase_smooth P κ M σ y phase' offAxis
  have wreal : ContDiffAt ℝ 2 (fun z => chartCoord P z ^ S.lowOrder *
      (1 - chartCoord P z) ^ S.highOrder) y :=
    (ht.pow S.lowOrder).mul ((contDiffAt_const.sub ht).pow S.highOrder)
  have wz : ContDiffAt ℝ 2 (fun z => weightPoly S.lowOrder S.highOrder (chartCoord P z)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y wreal
  have ph : ContDiffAt ℝ 2 (fun z => 1-heightRatio z^2) y :=
    contDiffAt_const.sub (hx.pow 2)
  have sineR : ContDiffAt ℝ 2 (fun z => if sine then polarSine z else 1) y := by
    cases sine
    · exact contDiffAt_const
    · exact ph.sqrt (polarSquare_pos y offAxis).ne'
  have pz : ContDiffAt ℝ 2 (fun z => (((1-heightRatio z^2)^S.axisPower *
      (if sine then polarSine z else 1) : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp y ((ph.pow _).mul sineR)
  have spline : ContDiffAt ℝ 2 (fun z => S.amp.toSpline.evalHalf (chartCoord P z) (heightRatio z)) y :=
    ReducedJet.mixedTrace_contDiffAt S.amp 0 0 y 2 ht hx interior.1 interior.2
  exact (((ang.mul wz).mul pz).mul spline)

theorem potentialScalar_ae_contDiffAt (P : ShapeParams) (S : PotScalar) (valid : IsShapeParams P) :
    ∀ᵐ y : Space ∂volume, ∀ (κ : FieldKey) (M : ℤ) (sine : Bool) (σ : ℝ),
      ContDiffAt ℝ 2 (scalarValue P κ M sine S σ) y := by
  filter_upwards [PressureShape.ae_offAxis, VelocityChart.ae_splineInterior P S.amp.toSpline valid.chartLength_pos]
    with y offAxis interior κ M sine σ
  exact potentialScalar_contDiffAt P S κ M sine σ y valid offAxis interior


/-- A common full-measure spatial set works for the adjoint pressure and for
all times. -/
theorem pressureValue_ae_contDiffAt (P : ShapeParams) (S : PotentialSeries) (valid : IsShapeParams P) :
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, ContDiffAt ℝ 2 (pressureValue P S σ) y := by
  have smooth : ∀ᵐ y : Space ∂volume, ∀ κ ∈ S.keys, ∀ σ : ℝ,
      ContDiffAt ℝ 2 (scalarValue P κ (labelAzimuth P.azimuthOrder κ.label)
        false (S.data κ).pressure σ) y := by
    rw [Filter.eventually_all_finset]
    intro κ _
    filter_upwards [potentialScalar_ae_contDiffAt P (S.data κ).pressure valid] with y hy σ
    exact hy _ _ _ _
  filter_upwards [smooth] with y hy σ
  exact Complex.reCLM.contDiff.contDiffAt.comp y (ContDiffAt.sum (fun κ hk => hy κ hk σ))

private theorem coordsOfComponents_smooth {y : Space} {p n z : Space → ℂ}
    (hp : ContDiffAt ℝ 2 p y) (hn : ContDiffAt ℝ 2 n y) (hz : ContDiffAt ℝ 2 z y) :
    ContDiffAt ℝ 2 (fun x => coordsOfComponents (p x) (n x) (z x)) y := by
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact (hp.add hn).div_const _
  · exact (hp.sub hn).div_const _
  · exact hz

theorem vectorPotential_ae_contDiffAt (P : ShapeParams) (S : PotentialSeries)
    (pick : PotKeyData → PotComponent → PotScalar) (valid : IsShapeParams P) :
    ∀ᵐ y : Space ∂volume, ∀ σ : ℝ, ContDiffAt ℝ 2 (vectorPotential P S pick σ) y := by
  have smooth : ∀ᵐ y : Space ∂volume, ∀ κ ∈ S.keys, ∀ b : PotComponent, ∀ σ : ℝ,
      ContDiffAt ℝ 2 (fun x => componentValue P κ (pick (S.data κ)) b σ x) y := by
    rw [Filter.eventually_all_finset]
    intro κ _
    filter_upwards [potentialScalar_ae_contDiffAt P (pick (S.data κ) .plus) valid,
      potentialScalar_ae_contDiffAt P (pick (S.data κ) .minus) valid,
      potentialScalar_ae_contDiffAt P (pick (S.data κ) .axial) valid] with y hp hn hz b σ
    cases b
    · exact hp _ _ _ _
    · exact hn _ _ _ _
    · exact hz _ _ _ _
  filter_upwards [smooth] with y hy σ
  exact realPartVec.contDiff.contDiffAt.comp y (ContDiffAt.sum (fun κ hk =>
    coordsOfComponents_smooth (hy κ hk .plus σ) (hy κ hk .minus σ) (hy κ hk .axial σ)))

end
end AlpogeBuckmaster.Translation.PotentialEvaluation
