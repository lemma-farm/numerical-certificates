import Translation.PressureTensorPoint
import Translation.PressureTensorKeyFormula
import Translation.PressureTensorSpline

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode ProfileKey
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open Breakdown.CellCert.GivenFields (heightRatio)
noncomputable section

set_option maxHeartbeats 500000 in
private theorem splineArgs_eval (c : ProfileField.Chart) (w : Tensor (Vec n))
    (p : Tensor (Vec m)) (q : Tensor (Vec c.parameters)) (P : ShapeParams) (σ : ℝ) (y : Space)
    (f : FieldLayout) (off : ℕ) (k : Fin f.count) :
    (pressureSplineArgs (evaluationLayout c) f off k).eval (pointChart c w p P q σ y) =
      .cons (radialKnots f off p) (.cons (heightKnots f off p) (.cons (coefficients f off k p)
        (.cons (fun _ => chartCoord P y) (.cons (fun _ => heightRatio y) .nil)))) := by
  unfold pressureSplineArgs
  rw [TensorMap.pipeMaps_eval]
  rfl

private theorem chartArgs_eval (c : ProfileField.Chart) (w : Tensor (Vec n))
    (p : Tensor (Vec m)) (q : Tensor (Vec c.parameters)) (P : ShapeParams) (σ : ℝ) (y : Space) :
    (pressureChartArgs (evaluationLayout c)).eval (pointChart c w p P q σ y) =
      .cons (fun _ => chartCoord P y) (.cons (fun _ => heightRatio y) (chartJetArgs P y)) := rfl

set_option maxHeartbeats 500000 in
/-- The packed per-key evaluator returns the paper pressure, its exact time
rate, and the Cartesian formula from the selected pressure spline piece. -/
theorem pressureKeyAt_eval (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (p : Tensor (Vec m))
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (f : FieldLayout) (off : ℕ) (k : Fin f.count)
    (offAxis : y 0 ≠ 0 ∨ y 1 ≠ 0) :
    let P := ProfileField.movedShapeParams c rs w.val q
    let K := (f.key k).paperKey
    let A := amplitudeAt f off p k
    (pressureKeyAt (evaluationLayout c) f off k).eval (pointChart c w.val p P q σ y) =
      valueResult (pressureKeyValue P K A σ y).re (keyTime P K A σ y).re
        (fun l => (keyDirectionalFormula f off p k P σ y (unitVector (l 0))).re) := by
  intro P K A
  unfold pressureKeyAt
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pairMaps_eval,
    TensorMap.pipeMaps_eval,TensorMap.pipeMaps_eval,
    splineArgs_eval c w.val p q P σ y f off k,splineJet_eval,
    phaseAt_eval c rs w p q σ y (f.key k) offAxis,chartArgs_eval c w.val p q P σ y]
  simp only [chartJetArgs, Tuple.append]
  rw [pressureContract_eval]
  exact contract_eq_key f off p k P σ y
    (ProfileField.shapeParams_valid c rs w).chartLength_pos rfl offAxis

end
end AlpogeBuckmaster.Translation.PressureShape
