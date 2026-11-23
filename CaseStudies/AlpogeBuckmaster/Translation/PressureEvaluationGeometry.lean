import Translation.PressureEvaluationDifferential

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio weightPoly)
open private plane unitPlane plane_ne_zero space_ne_zero radialTimeCharacter phase_factor weightAt
  from Translation.PressureEvaluation
open private line line_hasDerivAt alongLine multiplier multiplier_diff from Translation.PressureEvaluationDifferential
open Filter
open scoped Topology
noncomputable section

private theorem norm_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℝ → E} {d : E} {a : ℝ} (hf : HasDerivAt f d a) (hn : f a ≠ 0) :
    HasDerivAt (fun b => ‖f b‖) (inner ℝ (f a) d / ‖f a‖) a := by
  have h := (Real.hasDerivAt_sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).comp a hf.norm_sq
  convert h using 1
  · funext b
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [Real.sqrt_sq (norm_nonneg _)]
    have nz := norm_ne_zero_iff.mpr hn
    field_simp

private theorem line_zero (y v : Space) : line y v 0 = y := by simp [line]

private theorem radiusLine (y v : Space) (hy : y ≠ 0) :
    HasDerivAt (fun a => ‖line y v a‖) (inner ℝ y v / ‖y‖) 0 := by
  have h := norm_hasDerivAt (line_hasDerivAt y v) (by rwa [line_zero])
  rw [line_zero] at h
  exact h

private theorem coordinateLine (y v : Space) (i : Fin 3) :
    HasDerivAt (fun a => line y v a i) (v i) 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_hasDerivAt y v) (line_zero y v).symm

def radialChartDirectional (P : ShapeParams) (y v : Space) : ℝ :=
  P.chartLength * (inner ℝ y v / ‖y‖) / (‖y‖+P.chartLength)^2

def heightChartDirectional (y v : Space) : ℝ :=
  (v 2 * ‖y‖ - y 2 * (inner ℝ y v / ‖y‖)) / ‖y‖^2

private theorem radialChartLine (P : ShapeParams) (y v : Space) (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    HasDerivAt (fun a => chartCoord P (line y v a)) (radialChartDirectional P y v) 0 := by
  have r := radiusLine y v hy
  have den : ‖line y v 0‖+P.chartLength ≠ 0 := (add_pos_of_nonneg_of_pos (norm_nonneg _) hL).ne'
  convert r.div (r.add_const P.chartLength) den using 1
  · rfl
  · unfold radialChartDirectional
    rw [line_zero]
    ring

private theorem heightChartLine (y v : Space) (hy : y ≠ 0) :
    HasDerivAt (fun a => heightRatio (line y v a)) (heightChartDirectional y v) 0 := by
  have r := radiusLine y v hy
  have den : ‖line y v 0‖ ≠ 0 := by rw [line_zero]; exact norm_ne_zero_iff.mpr hy
  have h := (coordinateLine y v (2 : Fin 3)).div r den
  rw [line_zero] at h
  exact h

theorem fderiv_chartCoord_apply (P : ShapeParams) (y v : Space) (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    fderiv ℝ (chartCoord P) y v = radialChartDirectional P y v :=
  (alongLine (chartCoord_differentiableAt P hL hy) v).unique (radialChartLine P y v hL hy)

theorem fderiv_heightRatio_apply (y v : Space) (hy : y ≠ 0) :
    fderiv ℝ heightRatio y v = heightChartDirectional y v :=
  (alongLine (heightRatio_differentiableAt hy) v).unique (heightChartLine y v hy)

private theorem planeLine (y v : Space) : HasDerivAt (fun a => plane (line y v a)) (plane v) 0 :=
  (coordinateLine y v 0).ofReal_comp.add ((coordinateLine y v 1).ofReal_comp.mul_const Complex.I)

private def unitPlaneDirectional (y v : Space) : ℂ :=
  let z := plane y
  let d := plane v
  let r := ‖z‖
  (d*(r:ℂ) - z*((inner ℝ z d / r : ℝ) : ℂ)) / (r:ℂ)^2

private theorem unitPlaneLine (y v : Space) (hn : plane y ≠ 0) :
    HasDerivAt (fun a => unitPlane (line y v a)) (unitPlaneDirectional y v) 0 := by
  have pr := planeLine y v
  have nr := norm_hasDerivAt pr (by rwa [line_zero])
  have nz : (‖plane (line y v 0)‖ : ℂ) ≠ 0 := by
    rw [line_zero]
    exact_mod_cast norm_ne_zero_iff.mpr hn
  have h := pr.div nr.ofReal_comp nz
  rw [line_zero] at h
  exact h

private def timeDirectional (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v : Space) : ℂ :=
  radialTimeCharacter P κ σ y *
    ((↑((κ.phaseIndex : ℝ)*deriv P.radialPhase (‖y‖^2)*(2*inner ℝ y v)) : ℂ) * Complex.I)

private theorem timeLine (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v : Space)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2)) :
    HasDerivAt (fun a => radialTimeCharacter P κ σ (line y v a)) (timeDirectional P κ σ y v) 0 := by
  have r : HasDerivAt (fun a => ‖line y v a‖^2) (2*inner ℝ y v) 0 := by
    have h := (line_hasDerivAt y v).norm_sq
    rw [line_zero] at h
    exact h
  have d := hphase.hasDerivAt.comp_of_eq 0 r (by rw [line_zero])
  change HasDerivAt (fun a => P.radialPhase (‖line y v a‖^2)) _ 0 at d
  have realArg := (d.const_mul (κ.phaseIndex : ℝ)).const_add (2*Real.pi*(labelTime κ.label : ℝ)*σ)
  have h := (realArg.ofReal_comp.mul_const Complex.I).cexp
  simpa only [timeDirectional,radialTimeCharacter,line_zero,mul_assoc] using! h

/-- The angular derivative uses an integer power of the normalized Cartesian
plane coordinate. The radial derivative uses the derivative of the phase at
the squared radius. -/
def phaseDirectional (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v : Space) : ℂ :=
  let u := unitPlane y
  let m := labelAzimuth P.azimuthOrder κ.label
  ((m : ℂ)*u^(m-1)*unitPlaneDirectional y v) * radialTimeCharacter P κ σ y +
    u^m * timeDirectional P κ σ y v

private theorem phaseLine (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v : Space)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    HasDerivAt (fun a => keyPhase P κ σ (line y v a)) (phaseDirectional P κ σ y v) 0 := by
  have hn := plane_ne_zero offAxis
  have nz : (‖plane y‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hn
  have hu : unitPlane y ≠ 0 := div_ne_zero hn nz
  let u := unitPlane y
  let m := labelAzimuth P.azimuthOrder κ.label
  have dz := (hasDerivAt_zpow m u (Or.inl hu)).hasFDerivAt.restrictScalars ℝ
  have ang := dz.comp_hasDerivAt_of_eq 0 (unitPlaneLine y v hn) (by rw [line_zero])
  have angular : HasDerivAt (fun a => unitPlane (line y v a)^m)
      ((m : ℂ)*u^(m-1)*unitPlaneDirectional y v) 0 := by
    change HasDerivAt (fun a => unitPlane (line y v a)^m)
      (unitPlaneDirectional y v * ((m : ℂ)*u^(m-1))) 0 at ang
    simpa only [mul_comm (unitPlaneDirectional y v)] using ang
  have time := timeLine P κ σ y v hphase
  have both := angular.mul time
  simp only [line_zero] at both
  apply both.congr_of_eventuallyEq
  have near : {z : ℂ | z ≠ 0} ∈ 𝓝 (plane y) := isClosed_singleton.isOpen_compl.mem_nhds hn
  have con := (planeLine y v).continuousAt
  have near' : {z : ℂ | z ≠ 0} ∈ 𝓝 (plane (line y v 0)) := by rwa [line_zero]
  exact (con.tendsto.eventually near').mono (fun a ha => phase_factor P κ σ (line y v a) ha)

theorem fderiv_keyPhase_apply (P : ShapeParams) (κ : FieldKey) (σ : ℝ) (y v : Space)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    fderiv ℝ (keyPhase P κ σ) y v = phaseDirectional P κ σ y v :=
  (alongLine (keyPhase_differentiableAt P κ σ y hphase offAxis) v).unique (phaseLine P κ σ y v hphase offAxis)

private def weightDirectional (P : ShapeParams) (A : PressureKeyAmp) (y v : Space) : ℝ :=
  let t := chartCoord P y
  let x := heightRatio y
  let dt := radialChartDirectional P y v
  let dx := heightChartDirectional y v
  let low := A.lowOrder
  let high := A.highOrder
  let axis := A.axisOrder
  let B := 1-x^2
  (low*t^(low-1)*dt*(1-t)^high - t^low*(high*(1-t)^(high-1)*dt))*B^axis +
    t^low*(1-t)^high*(axis*B^(axis-1)*(-(2*x*dx)))

private theorem weightLine (P : ShapeParams) (A : PressureKeyAmp) (y v : Space)
    (hL : 0 < P.chartLength) (hy : y ≠ 0) :
    HasDerivAt (fun a => weightAt P A (line y v a)) (weightDirectional P A y v : ℂ) 0 := by
  have t := radialChartLine P y v hL hy
  have x := heightChartLine y v hy
  have h := (((t.fun_pow A.lowOrder).mul ((t.const_sub 1).fun_pow A.highOrder)).mul
    (((x.fun_pow 2).const_sub 1).fun_pow A.axisOrder)).ofReal_comp
  simp only [Pi.mul_apply,line_zero] at h
  convert h using 1
  · funext a
    simp only [weightAt,weightPoly,Complex.ofReal_mul]
  · simp only [weightDirectional,Complex.ofReal_inj]
    ring

private def multiplierDirectional (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp)
    (σ : ℝ) (y v : Space) : ℂ :=
  phaseDirectional P κ σ y v * weightAt P A y + keyPhase P κ σ y * (weightDirectional P A y v : ℂ)

private theorem fderiv_multiplier_apply (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp)
    (σ : ℝ) (y v : Space) (hL : 0 < P.chartLength)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    fderiv ℝ (multiplier P κ A σ) y v = multiplierDirectional P κ A σ y v := by
  have h := (phaseLine P κ σ y v hphase offAxis).mul (weightLine P A y v hL (space_ne_zero offAxis))
  simp only [line_zero] at h
  exact (alongLine (multiplier_diff P κ A σ y hL hphase offAxis) v).unique h

/-- Fully expanded directional derivative. Only the univariate radial-phase
derivative remains, along with the finite pressure coefficient sums. -/
def keyDirectionalFormula (f : FieldLayout) (off : ℕ) (w : Tensor (RealNode.Vec n)) (k : Fin f.count)
    (P : ShapeParams) (σ : ℝ) (y v : Space) : ℂ :=
  let t := chartCoord P y
  let x := heightRatio y
  let i := radialCell f off w t
  let j := heightCell f off w x
  let c := coefficients f off k w
  let A := amplitudeAt f off w k
  let K := (f.key k).paperKey
  multiplierDirectional P K A σ y v * cellValue f c i j t x + multiplier P K A σ y *
    ((radialChartDirectional P y v : ℂ)*cellPartialT f c i j t x +
      (heightChartDirectional y v : ℂ)*cellPartialX f c i j t x)

theorem keyDirectional_eq_formula (f : FieldLayout) (off : ℕ) (w : Tensor (RealNode.Vec n)) (k : Fin f.count)
    (P : ShapeParams) (σ : ℝ) (y v : Space) (hL : 0 < P.chartLength)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    keyDirectional f off w k P σ y v = keyDirectionalFormula f off w k P σ y v := by
  dsimp only [keyDirectional,keyDirectionalFormula]
  rw [fderiv_multiplier_apply _ _ _ _ _ _ hL hphase offAxis,
    fderiv_chartCoord_apply _ _ _ hL (space_ne_zero offAxis),
    fderiv_heightRatio_apply _ _ (space_ne_zero offAxis)]


def fieldDirectionalFormula (f : FieldLayout) (off : ℕ) (w : Tensor (RealNode.Vec n))
    (P : ShapeParams) (σ : ℝ) (y v : Space) : ℝ :=
  (∑ k : Fin f.count, keyDirectionalFormula f off w k P σ y v).re

theorem fieldDirectional_eq_formula (f : FieldLayout) (off : ℕ) (w : Tensor (RealNode.Vec n))
    (P : ShapeParams) (σ : ℝ) (y v : Space) (hL : 0 < P.chartLength)
    (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2)) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    fieldDirectional f off w P σ y v = fieldDirectionalFormula f off w P σ y v := by
  unfold fieldDirectional fieldDirectionalFormula
  exact congrArg Complex.re (Finset.sum_congr rfl fun k _ =>
    keyDirectional_eq_formula f off w k P σ y v hL hphase offAxis)

def pressureDirectionalFormula (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y v : Space) : ℝ :=
  fieldDirectionalFormula (s.field 0) (s.offset 0) w (R.paramsAt q) σ y v +
    ∑ i : Fin k, q i * fieldDirectionalFormula (s.field i.succ) (s.offset i.succ) w (R.paramsAt q) σ y v

/-- The affine pressure derivative uses the selected polynomials and their
chart partials with the explicit chart and phase derivatives. -/
theorem fderiv_pressure_eq_formula (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y v : Space) (hL : 0 < R.params.chartLength)
    (hphase : DifferentiableAt ℝ (R.paramsAt q).radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (centre : FieldAwayFromKnots (R.paramsAt q) (decode s w).centre y)
    (tangent : ∀ i, FieldAwayFromKnots (R.paramsAt q) ((decode s w).tangent i) y) :
    fderiv ℝ ((decode s w).pressure R q σ) y v = pressureDirectionalFormula s w R q σ y v := by
  rw [pressureDirectional_eq s w R q σ y v hL hphase offAxis centre tangent]
  unfold pressureDirectional pressureDirectionalFormula
  simp only [fieldDirectional_eq_formula _ _ _ (R.paramsAt q) σ y v hL hphase offAxis]

end
end AlpogeBuckmaster.Translation.PressureShape
