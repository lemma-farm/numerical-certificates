import Translation.PressureEvaluationTables

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (cellIndex heightRatio weightPoly)
open private injective_key from Translation.PressureShape
open private space_ne_zero weightAt from Translation.PressureEvaluation
open Filter
open scoped Topology
noncomputable section

private def line (y v : Space) (a : ℝ) : Space := y+a • v

private theorem line_hasDerivAt (y v : Space) : HasDerivAt (line y v) v 0 := by
  have d := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  simp only [id_eq,one_smul] at d
  exact d

private theorem alongLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Space → E} {y : Space} (d : DifferentiableAt ℝ F y) (v : Space) :
    HasDerivAt (fun a : ℝ => F (line y v a)) (fderiv ℝ F y v) 0 :=
  d.hasFDerivAt.comp_hasDerivAt_of_eq 0 (line_hasDerivAt y v) (by simp [line])

private def multiplier (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ) (z : Space) : ℂ :=
  keyPhase P κ σ z * weightAt P A z

private theorem multiplier_diff (P : ShapeParams) (κ : FieldKey) (A : PressureKeyAmp) (σ : ℝ) (y : Space)
    (hL : 0 < P.chartLength) (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) : DifferentiableAt ℝ (multiplier P κ A σ) y := by
  have hy := space_ne_zero offAxis
  have rt := chartCoord_differentiableAt P hL hy
  have xx := heightRatio_differentiableAt hy
  have radial : DifferentiableAt ℝ (fun z : Space => weightPoly A.lowOrder A.highOrder (chartCoord P z)) y :=
    Complex.ofRealCLM.differentiableAt.comp y ((rt.pow _).mul ((rt.const_sub 1).pow _))
  have axis : DifferentiableAt ℝ (fun z : Space => (((1-heightRatio z^2)^A.axisOrder : ℝ) : ℂ)) y :=
    Complex.ofRealCLM.differentiableAt.comp y (((xx.pow 2).const_sub 1).pow _)
  exact (keyPhase_differentiableAt P κ σ y hphase offAxis).mul (radial.mul axis)

/-- The pressure key slope contracts the packed polynomial's two termwise
partials with the chart derivative and adds the phase and weight derivative. -/
def keyDirectional (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n)) (k : Fin f.count)
    (P : ShapeParams) (σ : ℝ) (y v : Space) : ℂ :=
  let t := chartCoord P y
  let x := heightRatio y
  let i := radialCell f off w t
  let j := heightCell f off w x
  let c := coefficients f off k w
  let M := multiplier P (f.key k).paperKey (amplitudeAt f off w k) σ
  fderiv ℝ M y v * cellValue f c i j t x + M y *
    ((fderiv ℝ (chartCoord P) y v : ℂ)*cellPartialT f c i j t x +
      (fderiv ℝ heightRatio y v : ℂ)*cellPartialX f c i j t x)

theorem keyDirectional_eq (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n))
    (k : Fin f.count) (P : ShapeParams) (σ : ℝ) (y v : Space)
    (hL : 0 < P.chartLength) (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (away : AwayFromKnots P (splineAt f off w k) y) :
    fderiv ℝ (pressureKeyValue P (f.key k).paperKey (amplitudeAt f off w k) σ) y v =
      keyDirectional f off w k P σ y v := by
  let i := radialCell f off w (chartCoord P y)
  let j := heightCell f off w (heightRatio y)
  let A := amplitudeAt f off w k
  let K := (f.key k).paperKey
  let M := multiplier P K A σ
  let F := keyOnCell P K A σ i.val j.val
  have hy := space_ne_zero offAxis
  have localEq : pressureKeyValue P K A σ =ᶠ[𝓝 y] F :=
    keyValue_eventually_eq P K A σ y hL hy away
  rw [localEq.fderiv_eq]
  have dt := alongLine (chartCoord_differentiableAt P hL hy) v
  have dx := alongLine (heightRatio_differentiableAt hy) v
  have dM := alongLine (multiplier_diff P K A σ y hL hphase offAxis) v
  have dpoly := cellValue_hasDerivAt f (coefficients f off k w) i j dt dx
  have formula (z : Space) : F z =
      M z * cellValue f (coefficients f off k w) i j (chartCoord P z) (heightRatio z) := by
    dsimp only [F,M,keyOnCell,multiplier,A,amplitudeAt]
    rw [spline_piece_eq_cellValue f off w k i j]
    ring
  have product := dM.mul dpoly
  have dF : HasDerivAt (fun a : ℝ => F (line y v a)) (keyDirectional f off w k P σ y v) 0 := by
    simp_rw [formula]
    simpa only [line,zero_smul,add_zero,keyDirectional] using! product
  exact (alongLine (keyOnCell_differentiableAt P K A σ i.val j.val y hL hphase offAxis) v).unique dF

def fieldDirectional (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n))
    (P : ShapeParams) (σ : ℝ) (y v : Space) : ℝ :=
  (∑ k : Fin f.count, keyDirectional f off w k P σ y v).re

/-- The finite contraction is the author's directional pressure derivative
on a smooth pressure chart. -/
theorem fieldDirectional_eq (f : FieldLayout) (off : ℕ) (w : Tensor (Vec n))
    (P : ShapeParams) (σ : ℝ) (y v : Space)
    (hL : 0 < P.chartLength) (hphase : DifferentiableAt ℝ P.radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) (away : FieldAwayFromKnots P (fieldData f off w) y) :
    fderiv ℝ (shapePressure P (fieldData f off w) σ) y v = fieldDirectional f off w P σ y v := by
  let D := fieldData f off w
  let F (z : Space) := ∑ κ ∈ D.keys, pressureKeyValue P κ (D.amp κ) σ z
  have diff (κ : FieldKey) (hk : κ ∈ D.keys) :
      DifferentiableAt ℝ (pressureKeyValue P κ (D.amp κ) σ) y :=
    pressureKeyValue_differentiableAt P κ (D.amp κ) σ y hL hphase offAxis (away κ hk)
  have df : DifferentiableAt ℝ F y := DifferentiableAt.fun_sum diff
  change fderiv ℝ (Complex.reCLM ∘ F) y v = _
  rw [fderiv_comp y Complex.reCLM.differentiableAt df,ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply]
  change (fderiv ℝ F y v).re = _
  rw [show fderiv ℝ F y = _ from fderiv_fun_sum diff, sum_apply]
  change Complex.re (∑ κ ∈ keySet f, fderiv ℝ (pressureKeyValue P κ (D.amp κ) σ) y v) = _
  rw [keySet,Finset.sum_image (fun _ _ _ _ e => injective_key f e)]
  apply congrArg Complex.re
  apply Finset.sum_congr rfl
  intro k _
  rw [show D.amp (f.key k).paperKey = _ from fieldData_amplitude f off w k]
  have hk : (f.key k).paperKey ∈ D.keys :=
    Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩
  have awayK := away (f.key k).paperKey hk
  rw [show D.amp (f.key k).paperKey = _ from fieldData_amplitude f off w k] at awayK
  exact keyDirectional_eq f off w k P σ y v hL hphase offAxis awayK

def pressureDirectional (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y v : Space) : ℝ :=
  fieldDirectional (s.field 0) (s.offset 0) w (R.paramsAt q) σ y v +
    ∑ i : Fin k, q i * fieldDirectional (s.field i.succ) (s.offset i.succ) w (R.paramsAt q) σ y v

theorem pressureDirectional_eq (s : Layout k) (w : Tensor (Data s)) (R : ProfileShapeEntry k)
    (q : Fin k → ℝ) (σ : ℝ) (y v : Space) (hL : 0 < R.params.chartLength)
    (hphase : DifferentiableAt ℝ (R.paramsAt q).radialPhase (‖y‖^2))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (centre : FieldAwayFromKnots (R.paramsAt q) (decode s w).centre y)
    (tangent : ∀ i, FieldAwayFromKnots (R.paramsAt q) ((decode s w).tangent i) y) :
    fderiv ℝ ((decode s w).pressure R q σ) y v = pressureDirectional s w R q σ y v := by
  have h := pressure_differentiableAt R (decode s w) q σ y hL hphase offAxis centre tangent
  have member (i : Fin (k+1)) (away : FieldAwayFromKnots (R.paramsAt q)
      (fieldData (s.field i) (s.offset i) w) y) :
      HasDerivAt (fun a : ℝ => shapePressure (R.paramsAt q) (fieldData (s.field i) (s.offset i) w) σ
        (line y v a)) (fieldDirectional (s.field i) (s.offset i) w (R.paramsAt q) σ y v) 0 := by
    rw [← fieldDirectional_eq _ _ _ (R.paramsAt q) σ y v hL hphase offAxis away]
    exact alongLine (shapePressure_differentiableAt (R.paramsAt q) _ σ y hL hphase offAxis away) v
  exact (alongLine h v).unique
    ((member 0 centre).add (HasDerivAt.fun_sum fun i _ => (member i.succ (tangent i)).const_mul (q i)))

end
end AlpogeBuckmaster.Translation.PressureShape
