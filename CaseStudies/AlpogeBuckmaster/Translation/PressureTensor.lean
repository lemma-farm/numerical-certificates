import Translation.PressureTensorKey
import Translation.PressureTensorAE
import Translation.PressureEvaluationPhase

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio)
open MeasureTheory Filter
open private weightAt space_ne_zero from Translation.PressureEvaluation
noncomputable section

private theorem sum_finRange {A : Type*} [AddCommMonoid A] (f : Fin n → A) :
    ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.ofFn_id, List.map_ofFn, List.sum_ofFn]
  rfl

set_option maxHeartbeats 650000 in
/-- A pressure field's finite map sums all keys in the orbit table at the
same moved chart, regardless of the field's polynomial or knot counts. -/
theorem pressureFieldAt_formula_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (f : FieldLayout) (off : ℕ)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    let P := ProfileField.movedShapeParams c rs w.val q
    (pressureFieldAt (evaluationLayout c) f off).eval (pointChart c w.val p P q σ y) =
      valueResult (fieldValue f off p P σ y) (fieldTime f off p P σ y)
        (fun j => fieldDirectionalFormula f off p P σ y (unitVector (j 0))) := by
  intro P
  refine (sumResults_eval (List.finRange f.count) (pressureKeyAt (evaluationLayout c) f off)
    (pointChart c w.val p P q σ y)
    (fun k => (pressureKeyValue P (f.key k).paperKey (amplitudeAt f off p k) σ y).re)
    (fun k => (keyTime P (f.key k).paperKey (amplitudeAt f off p k) σ y).re)
    (fun k j => (keyDirectionalFormula f off p k P σ y (unitVector (j 0))).re)
    (fun k _ => pressureKeyAt_eval c rs w p q σ y f off k offAxis)).trans ?_
  simp only [sum_finRange, fieldTime, fieldDirectionalFormula, fieldValue, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  change (keyPhase P (f.key k).paperKey σ y * (weightAt P (amplitudeAt f off p k) y *
    (splineAt f off p k).evalHalf (chartCoord P y) (heightRatio y))).re = _
  rw [spline_eq_cellValue]

private theorem chartLength_pos (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (q : Tensor (Vec c.parameters)) :
    0 < (ProfileField.movedShapeParams c rs w.val q).chartLength :=
  (ProfileField.shapeParams_valid c rs w).chartLength_pos

/-- The same evaluator reads any one pressure table, including a tangent
before multiplication by its parameter coefficient. -/
theorem pressureFieldAt_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (f : FieldLayout) (off : ℕ)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (away : FieldAwayFromKnots (ProfileField.movedShapeParams c rs w.val q) (fieldData f off p) y) :
    let P := ProfileField.movedShapeParams c rs w.val q
    let D := fieldData f off p
    ((pipeMaps (pressurePoint c) (pressureFieldAt (evaluationLayout c) f off)).eval
      (pressureInputs c w.val p q σ y)) =
      valueResult (shapePressure P D σ y) (deriv (fun τ => shapePressure P D τ y) σ)
        (fun j => fderiv ℝ (shapePressure P D σ) y (unitVector (j 0))) := by
  intro P D
  rw [TensorMap.pipeMaps_eval,pressurePoint_eval c rs w.val p q σ y,
    pressureFieldAt_formula_eval c rs w p q σ y f off offAxis, fieldValue_eq,
    (fieldTime_hasDerivAt f off p P σ y).deriv]
  have hL := chartLength_pos c rs w q
  have hph := movedRadialPhase_differentiableAt c rs w q
    (pow_pos (norm_pos_iff.mpr (space_ne_zero offAxis)) 2)
  congr 1
  funext j
  rw [fieldDirectional_eq _ _ _ P σ y _ hL hph offAxis away,
    fieldDirectional_eq_formula _ _ _ P σ y _ hL hph offAxis]

set_option maxHeartbeats 650000 in
/-- Full affine contraction of the packed pressure centre and tangent tables. -/
theorem affineAt_formula_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (s : Layout c.parameters) (p : Tensor (Data s))
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space) (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    let Q : Tensor (Vec c.parameters) := fun j => q (j 0)
    let P := ProfileField.movedShapeParams c rs w.val Q
    let v (i : Fin (c.parameters+1)) := fieldValue (s.field i) (s.offset i) p P σ y
    let t (i : Fin (c.parameters+1)) := fieldTime (s.field i) (s.offset i) p P σ y
    let g (i : Fin (c.parameters+1)) (j : Coord [3]) :=
      fieldDirectionalFormula (s.field i) (s.offset i) p P σ y (unitVector (j 0))
    (affineAt c s).eval (pointChart c w.val p P Q σ y) =
      valueResult (v 0 + ∑ i : Fin c.parameters, q i * v i.succ)
        (t 0 + ∑ i : Fin c.parameters, q i * t i.succ)
        (fun j => g 0 j + ∑ i : Fin c.parameters, q i * g i.succ j) := by
  intro Q P v t g
  let l := evaluationLayout c
  let env : Tuple Tensor (AtPoint l (Data s).shape.head!) := pointChart c w.val p P Q σ y
  let m (i : Fin c.parameters) : TensorMap (AtPoint l (Data s).shape.head!) Result :=
    pipeMaps (pairMaps (coefficientAt l i) (pressureFieldAt l (s.field i.succ) (s.offset i.succ))) scaleResult
  have h (i : Fin c.parameters) : (m i).eval env = valueResult (q i*v i.succ)
      (q i*t i.succ) (fun j => q i*g i.succ j) := by
    unfold m
    erw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,coefficientAt_eval,
      pressureFieldAt_formula_eval c rs w p Q σ y _ _ offAxis]
    change scaleResult.eval ((Tuple.cons (F:=Tensor) (a:=R0) (fun _ => q i) .nil).append
      (valueResult (v i.succ) (t i.succ) (g i.succ))) = _
    exact scaleResult_eval (q i) (v i.succ) (t i.succ) (g i.succ)
  change (pipeMaps (pairMaps (pressureFieldAt l (s.field 0) (s.offset 0))
    (sumResults ((List.finRange c.parameters).map m))) addResults).eval env = _
  erw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,
    pressureFieldAt_formula_eval c rs w p Q σ y _ _ offAxis,
    sumResults_eval (List.finRange c.parameters) m env (fun i => q i*v i.succ)
      (fun i => q i*t i.succ) (fun i j => q i*g i.succ j) (fun i _ => h i), addResults_eval]
  simp only [sum_finRange]
  rfl

/-- On the smooth chart, the packed pressure jet is the actual affine
pressure and its canonical time and spatial derivatives. -/
theorem evaluatePressure_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (s : Layout c.parameters) (p : Tensor (Data s))
    (R : ProfileShapeEntry c.parameters) (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space)
    (params : R.paramsAt q = ProfileField.movedShapeParams c rs w.val (fun j => q (j 0)))
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0)
    (centre : FieldAwayFromKnots (R.paramsAt q) (decode s p).centre y)
    (tangent : ∀ i, FieldAwayFromKnots (R.paramsAt q) ((decode s p).tangent i) y) :
    (evaluatePressure c s).eval (pressureInputs c w.val p (fun j => q (j 0)) σ y) =
      valueResult ((decode s p).pressure R q σ y) (deriv (fun τ => (decode s p).pressure R q τ y) σ)
        (fun j => fderiv ℝ ((decode s p).pressure R q σ) y (unitVector (j 0))) := by
  have hL : 0 < R.params.chartLength := by
    change 0 < (R.paramsAt q).chartLength
    rw [params]
    exact chartLength_pos c rs w _
  have hph : DifferentiableAt ℝ (R.paramsAt q).radialPhase (‖y‖^2) := by
    rw [params]
    exact movedRadialPhase_differentiableAt c rs w _ (pow_pos (norm_pos_iff.mpr (space_ne_zero offAxis)) 2)
  unfold evaluatePressure
  erw [TensorMap.pipeMaps_eval,pressurePoint_eval c rs w.val p (fun j => q (j 0)) σ y,
    affineAt_formula_eval c rs w s p q σ y offAxis]
  rw [← params, (pressureTime_hasDerivAt s p R q σ y).deriv]
  change valueResult (pressureValue s p R q σ y) _ _ = _
  rw [pressureValue_eq]
  congr 1
  funext j
  rw [pressureDirectional_eq s p R q σ y _ hL hph offAxis centre tangent]
  simp only [pressureDirectional, fieldDirectional_eq_formula _ _ _ (R.paramsAt q) σ y _ hL hph offAxis]

/-- No smoothness premise is needed in the integral. The axis and the finite
chart-knot sets have zero volume, and the packed phase is smooth elsewhere. -/
theorem ae_evaluatePressure_eq (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (s : Layout c.parameters) (p : Tensor (Data s))
    (R : ProfileShapeEntry c.parameters) (q : Fin c.parameters → ℝ) (σ : ℝ)
    (params : R.paramsAt q = ProfileField.movedShapeParams c rs w.val (fun j => q (j 0))) :
    ∀ᵐ y : Space ∂volume,
      (evaluatePressure c s).eval (pressureInputs c w.val p (fun j => q (j 0)) σ y) =
        valueResult ((decode s p).pressure R q σ y) (deriv (fun τ => (decode s p).pressure R q τ y) σ)
          (fun j => fderiv ℝ ((decode s p).pressure R q σ) y (unitVector (j 0))) := by
  have hL : 0 < (R.paramsAt q).chartLength := by
    rw [params]
    exact chartLength_pos c rs w _
  have hcentre := ae_fieldAwayFromKnots (R.paramsAt q) (decode s p).centre hL
  have htangent := ae_all_iff.2 (fun i : Fin c.parameters =>
    ae_fieldAwayFromKnots (R.paramsAt q) ((decode s p).tangent i) hL)
  filter_upwards [ae_offAxis, hcentre, htangent] with y ha hc ht
  exact evaluatePressure_eval c rs w s p R q σ y params ha hc ht

/-- Restricting the same almost-everywhere identity supplies an individual
pressure table on the matching ball and on exterior test domains. -/
theorem ae_pressureFieldAt_eq (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (f : FieldLayout) (off : ℕ) :
    let P := ProfileField.movedShapeParams c rs w.val q
    let D := fieldData f off p
    ∀ᵐ y : Space ∂volume,
      (pipeMaps (pressurePoint c) (pressureFieldAt (evaluationLayout c) f off)).eval
        (pressureInputs c w.val p q σ y) =
        valueResult (shapePressure P D σ y) (deriv (fun τ => shapePressure P D τ y) σ)
          (fun j => fderiv ℝ (shapePressure P D σ) y (unitVector (j 0))) := by
  intro P D
  filter_upwards [ae_offAxis, ae_fieldAwayFromKnots P D (chartLength_pos c rs w q)] with y ha hk
  exact pressureFieldAt_eval c rs w p q σ y f off ha hk

end
end AlpogeBuckmaster.Translation.PressureShape
