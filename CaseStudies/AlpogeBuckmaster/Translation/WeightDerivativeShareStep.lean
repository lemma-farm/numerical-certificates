import Certificate.WeightDerivativeShare
import Translation.ChartBoundEvaluation
import Translation.JetSelectedIndex

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.GivenFields (ChartParams chartT heightRatio)
open private boundQuery ChartQuery from Certificate.ChartBoundEvaluation
open private four lookup_result from Translation.ChartBoundEvaluation
open private stepTables_eval from Auxiliary.InstanceDataWeightMirror
open private stepCombine from Certificate.WeightDerivativeShare
open private boundPower_eval from Translation.ChartBoundPoint
open private sumPositions lookup from NumericalCertificates.Real
open private withInputs inputRefs liftRefs withBound withVars scalarSlot from NumericalCertificates.DSL
noncomputable section

attribute [local irreducible] stepData stepLookup boundQuery stepCombine boundCoordinates

private theorem sub_eval (a b : Expr V .real) (env : ∀ {k}, V k → Scalar k) :
    (a-b).eval env = (a.eval env : ℝ)-b.eval env := rfl

private theorem stepCombine_eval (decay : ℤ) (z t u l : ℝ) :
    (stepCombine decay).eval (.cons (fun _ => z) (.cons (fun _ => t)
      (.cons (fun _ => u) (.cons (fun _ => l) .nil)))) =
    .cons (fun _ => (1-t)^decay * (if 0 ≤ z then u else l)) .nil := by
  unfold stepCombine
  apply congrArg (fun f : Tensor R0 => Tuple.cons f (.nil : Tuple Tensor []))
  funext a
  simp only [withVars,scalarSlot,Step.eval,selectTensors,sumPositions,boundPower_eval,
    JetSpline.nonnegativeSide_eval,sub_eval,Expr.eval,lookup,Tuple.get]
  by_cases hz : 0 ≤ z <;> simp [hz, Coord]

/-- Exact lookup of a step table on either half-space with the paper's upper
value at every point of the plane. -/
theorem chartStepInput_eval (length : Fin width) (b : StepBlock width)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (chartStepInput length b).eval (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => (decodeStep b w).eval P y) .nil := by
  let t := stepData b w
  let s := decodeStep b w
  let env : Tuple Tensor [CVec width,Vec 3] := .cons w (.cons (fun u => y (u 0)) .nil)
  have tables : (InstanceDataWeightMirror.stepTables b).eval (.cons w .nil) =
      .cons (t.get .here) (.cons (t.get (.next .here)) (.cons (t.get (.next (.next .here)))
        (.cons (t.get (.next (.next (.next .here)))) .nil))) :=
    (stepTables_eval b w).trans (four t)
  let r : Tensor R0 := fun _ => ‖y‖
  let z : Tensor R0 := fun _ => y 2
  let u : Tensor R0 := fun _ => chartT P y
  let v : Tensor R0 := fun _ => heightRatio y
  let nv : Tensor R0 := fun _ => -heightRatio y
  let origin : Tensor R0 := fun _ => (w (vecCoord length)).re
  have query : (boundQuery length ⟨b,0,length⟩).eval env =
      .cons (t.get .here) (.cons (t.get (.next .here)) (.cons (t.get (.next (.next .here)))
        (.cons (t.get (.next (.next (.next .here)))) (.cons r (.cons z (.cons u (.cons v (.cons nv (.cons origin .nil))))))))) := by
    simp only [boundQuery,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    erw [tables,boundCoordinates_eval length length w y P hL]
    rfl
  have upper := lookup_result (t.get .here) (t.get (.next .here)) (t.get (.next (.next .here)))
    (chartT P y) (heightRatio y)
  have lower := lookup_result (t.get .here) (t.get (.next .here)) (t.get (.next (.next (.next .here))))
    (chartT P y) (-heightRatio y)
  change (chartStepInput length b).eval env = _
  simp only [chartStepInput,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,query]
  erw [upper,lower]
  change (stepCombine b.decay).eval (.cons z (.cons u
    (.cons (fun _ => s.upperValue P y) (.cons (fun _ => s.lowerValue P y) .nil)))) = _
  rw [stepCombine_eval]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
