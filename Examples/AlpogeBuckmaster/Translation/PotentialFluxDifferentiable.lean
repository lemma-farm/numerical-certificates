import Mathlib.Analysis.Matrix.Normed
import Translation.PressureTensorAE
import Translation.PressureEvaluationPhase

namespace AlpogeBuckmaster.Translation.PotentialEvaluation
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellCert.GivenFields (heightRatio radialVec polarVecQ qOf)
open Breakdown.PotentialShape
open Breakdown.CellReduction.Instantiation
open PressureShape (AwayFromKnots chartCoord_differentiableAt heightRatio_differentiableAt
  pressureKeyValue_differentiableAt radialPhase_differentiableAt)
open private plane unitPlane plane_ne_zero space_ne_zero plane_differentiableAt unitPlane_exp
  from Translation.PressureEvaluation
open private ae_not_mem_list ae_chartCoord_ne ae_heightRatio_ne from Translation.PressureTensorAE
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

set_option maxHeartbeats 550000

private theorem polarSine_differentiableAt (y : Space) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    DifferentiableAt ℝ polarSine y := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr (space_ne_zero offAxis)
  have hs : 0 < (y 0)^2 + (y 1)^2 := by
    rcases offAxis with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hr : (y 2)^2 < ‖y‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    linarith
  have hx : 0 < 1-(heightRatio y)^2 := by
    unfold heightRatio
    rw [div_pow]
    have hd := (div_lt_one (sq_pos_of_pos hn)).2 hr
    linarith
  exact ((heightRatio_differentiableAt (space_ne_zero offAxis)).pow 2 |>.const_sub 1).sqrt hx.ne'

private theorem componentValue_differentiableAt (P : ShapeParams) (κ : FieldKey) (S : PotScalar)
    (c : PotComponent) (σ : ℝ) (y : Space) (hP : IsShapeParams P)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (away : AwayFromKnots P S.amp.toSpline y) :
    DifferentiableAt ℝ (componentValue P κ (fun _ => S) c σ) y := by
  let A : PressureKeyAmp := ⟨S.amp.toSpline,S.lowOrder,S.highOrder,S.axisPower⟩
  let W (z : Space) := if c.carriesSine then polarSine z else 1
  let G (z : Space) := pressureKeyValue P κ A σ z * (W z : ℂ) * unitPlane z ^ c.shift
  have hn := plane_ne_zero offAxis
  have hp := plane_differentiableAt y
  have hbase := pressureKeyValue_differentiableAt P κ A σ y hP.chartLength_pos
    (radialPhase_differentiableAt P hP (sq_nonneg _)) offAxis away
  have hw : DifferentiableAt ℝ W y := by
    cases c <;> simp only [W, PotComponent.carriesSine, Bool.false_eq_true, ite_false, ite_true]
    · exact polarSine_differentiableAt y offAxis
    · exact polarSine_differentiableAt y offAxis
    · exact differentiableAt_const _
  have hnorm := Complex.ofRealCLM.differentiableAt.comp y (hp.norm ℂ hn)
  have den : (‖plane y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have hu : unitPlane y ≠ 0 := div_ne_zero hn den
  have hunit : DifferentiableAt ℝ unitPlane y := by
    change DifferentiableAt ℝ (fun z => plane z / (‖plane z‖ : ℂ)) y
    simp only [div_eq_mul_inv]
    exact hp.mul (hnorm.inv den)
  have hpower : DifferentiableAt ℝ (fun z => unitPlane z ^ c.shift) y :=
    (((differentiableAt_id : DifferentiableAt ℂ id (unitPlane y)).zpow
      (Or.inl hu)).restrictScalars ℝ).comp y hunit
  have hG : DifferentiableAt ℝ G y :=
    (hbase.mul (Complex.ofRealCLM.differentiableAt.comp y hw)).mul hpower
  apply hG.congr_of_eventuallyEq
  have near : {z : ℂ | z ≠ 0} ∈ 𝓝 (plane y) := isClosed_singleton.isOpen_compl.mem_nhds hn
  filter_upwards [hp.continuousAt.tendsto.eventually near] with z hz
  have phase :
      Complex.exp (↑(2 * Real.pi * (labelTime κ.label : ℝ) * σ +
        ((labelAzimuth P.azimuthOrder κ.label + c.shift : ℤ) : ℝ) * pointAngle z +
        (κ.phaseIndex : ℝ) * P.radialPhase (‖z‖^2)) * Complex.I) =
      keyPhase P κ σ z * unitPlane z ^ c.shift := by
    rw [unitPlane_exp z hz, ← Complex.exp_int_mul, keyPhase, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  unfold componentValue PotentialShape.scalarValue G
  rw [phase]
  simp only [pressureKeyValue, A, W, Complex.ofReal_mul]
  ring

private theorem fluxVector_differentiableAt (P : ShapeParams) (κ : FieldKey) (K : PotKeyData)
    (c : PotComponent) (σ : ℝ) (y : Space) (i : Fin 3) (hP : IsShapeParams P)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (hr : AwayFromKnots P (K.radialFlux c).amp.toSpline y)
    (hp : AwayFromKnots P (K.polarFlux c).amp.toSpline y) :
    DifferentiableAt ℝ (fun z => fluxVector P κ K c σ z i) y := by
  have hn := space_ne_zero offAxis
  have hN : DifferentiableAt ℝ (fun z : Space => ‖z‖) y := differentiableAt_id.norm ℝ hn
  have r (j : Fin 3) : DifferentiableAt ℝ (fun z => radialVec z j) y := by
    have p : DifferentiableAt ℝ (fun z : Space => z j) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt
    simp only [radialVec, div_eq_mul_inv]
    exact p.mul (hN.inv (norm_ne_zero_iff.mpr hn))
  have x := heightRatio_differentiableAt hn
  have p : DifferentiableAt ℝ (fun z => polarVecQ z i) y := by
    fin_cases i
    · change DifferentiableAt ℝ (fun z => heightRatio z * z 0 / ‖z‖) y
      rw [show (fun z : Space => heightRatio z * z 0 / ‖z‖) = heightRatio * (fun z => radialVec z 0)
        by funext z; exact mul_div_assoc _ _ _]
      exact x.mul (r 0)
    · change DifferentiableAt ℝ (fun z => heightRatio z * z 1 / ‖z‖) y
      rw [show (fun z : Space => heightRatio z * z 1 / ‖z‖) = heightRatio * (fun z => radialVec z 1)
        by funext z; exact mul_div_assoc _ _ _]
      exact x.mul (r 1)
    · simpa [polarVecQ,qOf] using ((x.pow 2).const_sub 1).neg
  exact ((componentValue_differentiableAt P κ (K.radialFlux c) c σ y hP offAxis hr).mul
    (Complex.ofRealCLM.differentiableAt.comp y (r i))).add
    ((componentValue_differentiableAt P κ (K.polarFlux c) c σ y hP offAxis hp).mul
    (Complex.ofRealCLM.differentiableAt.comp y p))

/-- The radial and polar splines, including those without matching boundary
traces, are differentiable in each open chart cell. The cell walls and
the rotation axis have zero spatial volume. -/
theorem fluxMap_joint_ae_differentiable (P : ShapeParams) (F : PotentialSeries) (hP : IsShapeParams P) :
    ∀ᵐ y : Space ∂volume, ∀ σ, DifferentiableAt ℝ (fluxMap P F σ) y := by
  have away (S : PotScalar) : ∀ᵐ y : Space ∂volume, AwayFromKnots P S.amp.toSpline y := by
    let M := S.amp.toSpline.mesh
    filter_upwards [ae_not_mem_list _ (M.tBreaks.drop 1).dropLast (ae_chartCoord_ne P hP.chartLength_pos),
      ae_not_mem_list _ (M.xBreaks.drop 1).dropLast ae_heightRatio_ne] using fun _ ht hx => ⟨ht,hx⟩
  have keys : ∀ᵐ y : Space ∂volume, ∀ κ ∈ F.keys, ∀ c,
      AwayFromKnots P ((F.data κ).radialFlux c).amp.toSpline y ∧
      AwayFromKnots P ((F.data κ).polarFlux c).amp.toSpline y := by
    apply (ae_ball_iff F.keys.finite_toSet.countable).2
    intro κ _
    have one : ∀ c, ∀ᵐ y : Space ∂volume,
        AwayFromKnots P ((F.data κ).radialFlux c).amp.toSpline y ∧
        AwayFromKnots P ((F.data κ).polarFlux c).amp.toSpline y := by
      intro c
      filter_upwards [away ((F.data κ).radialFlux c), away ((F.data κ).polarFlux c)]
      exact fun _ a b => ⟨a,b⟩
    filter_upwards [one .plus, one .minus, one .axial] with y hp hm hz c
    cases c
    · exact hp
    · exact hm
    · exact hz
  filter_upwards [PressureShape.ae_offAxis,keys] with y offAxis hy
  intro σ
  have entry (a i : Fin 3) : DifferentiableAt ℝ (fun z => fluxEntry P F σ z a i) y := by
    apply Complex.reCLM.differentiableAt.comp y
    apply DifferentiableAt.fun_sum
    intro κ hk
    have d (c : PotComponent) := fluxVector_differentiableAt P κ (F.data κ) c σ y i hP offAxis
      (hy κ hk c).1 (hy κ hk c).2
    fin_cases a
    · simp only [coordsOfComponents, div_eq_mul_inv]
      exact ((d .plus).add (d .minus)).mul_const _
    · simp only [coordsOfComponents, div_eq_mul_inv]
      exact ((d .plus).sub (d .minus)).mul_const _
    · exact d .axial
  let K : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Space →L[ℝ] Space) :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toEuclideanLin.toLinearMap).toContinuousLinearMap
  have hentry : DifferentiableAt ℝ (fun z => Matrix.of fun a i => fluxEntry P F σ z a i) y := by
    apply differentiableAt_pi.2
    intro a
    exact differentiableAt_pi.2 (entry a)
  change DifferentiableAt ℝ (fun z => K (Matrix.of fun a i => fluxEntry P F σ z a i)) y
  exact K.differentiableAt.comp y hentry

theorem fluxMap_ae_differentiable (P : ShapeParams) (F : PotentialSeries) (hP : IsShapeParams P) (σ : ℝ) :
    ∀ᵐ y : Space ∂volume, DifferentiableAt ℝ (fluxMap P F σ) y :=
  (fluxMap_joint_ae_differentiable P F hP).mono fun _ h => h σ


end
end AlpogeBuckmaster.Translation.PotentialEvaluation
