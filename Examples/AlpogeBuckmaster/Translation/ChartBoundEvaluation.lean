import Certificate.ChartBoundEvaluation
import Translation.ChartBoundPoint
import Translation.ChartStepLookup
import Translation.WeightEnclosureBounds
import Auxiliary.InstanceDataWeightMirror

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.GivenFields (ChartParams chartT heightRatio)
open private boundQuery ChartQuery from Certificate.ChartBoundEvaluation
open private stepTables_eval from Auxiliary.InstanceDataWeightMirror
noncomputable section

private theorem one_output (v : Tuple Tensor [R0]) : v = .cons (v.get .here) .nil := by
  cases v with | cons x xs => cases xs; rfl

private theorem four (v : Tuple Tensor [a,b,c,d]) : v =
    .cons (v.get .here) (.cons (v.get (.next .here)) (.cons (v.get (.next (.next .here)))
      (.cons (v.get (.next (.next (.next .here)))) .nil))) := by
  cases v with | cons x xs =>
    cases xs with | cons y ys =>
      cases ys with | cons z zs =>
        cases zs with | cons w ws => cases ws; rfl

attribute [local irreducible] stepData stepLookup boundQuery combineChartBound boundCoordinates

private theorem lookup_result (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1)))
    (M : Tensor (Mat nt nx)) (u v : ℝ) :
    (stepLookup nt nx).eval (.cons tk (.cons xk (.cons M (.cons (fun _ => u) (.cons (fun _ => v) .nil))))) =
    .cons (fun _ => stepMatrixValue M
      (Breakdown.CellCert.GivenFields.cellIndex (List.ofFn (tk ∘ vecCoord)) u)
      (Breakdown.CellCert.GivenFields.cellIndex (List.ofFn (xk ∘ vecCoord)) v)) .nil := by
  rw [one_output ((stepLookup nt nx).eval _)]
  exact congrArg (fun f : Tensor R0 => Tuple.cons f .nil) (funext (stepLookup_eval tk xk M u v))

/-- Exact Cartesian evaluation of a chart bound on its original packed
weights, including the origin, both half-spaces and every knot. -/
theorem chartBoundInput_eval (length : Fin width) (b : ChartBoundLayout width)
    (w : Tensor (CVec width)) (y : Space) (P : ChartParams) (hL : P.L0 = (w (vecCoord length)).re) :
    (chartBoundInput length b).eval (.cons w (.cons (fun u => y (u 0)) .nil)) =
      .cons (fun _ => (decodeChartBound b w).eval P y) .nil := by
  let t := stepData b.step w
  let s := decodeStep b.step w
  let env : Tuple Tensor [CVec width,Vec 3] := .cons w (.cons (fun u => y (u 0)) .nil)
  have tables : (InstanceDataWeightMirror.stepTables b.step).eval (.cons w .nil) =
      .cons (t.get .here) (.cons (t.get (.next .here)) (.cons (t.get (.next (.next .here)))
        (.cons (t.get (.next (.next (.next .here)))) .nil))) :=
    (stepTables_eval b.step w).trans (four t)
  let r : Tensor R0 := fun _ => ‖y‖
  let z : Tensor R0 := fun _ => y 2
  let u : Tensor R0 := fun _ => chartT P y
  let v : Tensor R0 := fun _ => heightRatio y
  let nv : Tensor R0 := fun _ => -heightRatio y
  let origin : Tensor R0 := fun _ => (w (vecCoord b.origin)).re
  have query : (boundQuery length b).eval env =
      .cons (t.get .here) (.cons (t.get (.next .here)) (.cons (t.get (.next (.next .here)))
        (.cons (t.get (.next (.next (.next .here)))) (.cons r (.cons z (.cons u (.cons v (.cons nv (.cons origin .nil))))))))) := by
    simp only [boundQuery,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
    erw [tables,boundCoordinates_eval length b.origin w y P hL]
    rfl
  have upper := lookup_result (t.get .here) (t.get (.next .here)) (t.get (.next (.next .here)))
    (chartT P y) (heightRatio y)
  have lower := lookup_result (t.get .here) (t.get (.next .here)) (t.get (.next (.next (.next .here))))
    (chartT P y) (-heightRatio y)
  change (chartBoundInput length b).eval env = _
  simp only [chartBoundInput,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,query]
  erw [upper,lower]
  change (combineChartBound b.tPower b.step.decay).eval (.cons r (.cons z (.cons u (.cons origin
    (.cons (fun _ => s.upperValue P y) (.cons (fun _ => s.lowerValue P y) .nil)))))) = _
  rw [combineChartBound_eval]
  simp only [norm_eq_zero]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
