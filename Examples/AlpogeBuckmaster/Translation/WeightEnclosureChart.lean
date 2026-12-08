import Certificate.WeightEnclosureChart
import Translation.ChartBoundEvaluation
import Translation.WeightEnclosureNorms
import Translation.WeightEnclosureSpeed
import Auxiliary.ShiftFields

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Breakdown
open Breakdown.CellCert.GivenFields (ChartParams)
open TensorMap (pipeMaps_eval pairMaps_eval)
noncomputable section

attribute [local irreducible] chartBoundInput ShiftEnclosure.referenceField

theorem chartSpeedInputs_eval (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [CVec width,Vec 3,Vec 3,R0,R0]) (env : Tuple Tensor Γ)
    (w : Tensor (CVec width)) (W y : Space) (a ε : ℝ) (P : ChartParams)
    (read : source.eval env = .cons w (.cons (vector W) (.cons (vector y)
      (.cons (fun _ => a) (.cons (fun _ => ε) .nil)))))
    (hL : P.L0 = readReal w length) :
    (chartSpeedInputs length b source).eval env =
      speedArgs W y a ((decodeChartBound b w).eval P y) ε := by
  simp only [chartSpeedInputs,pipeMaps_eval,pairMaps_eval,read]
  let point := (chartBoundInput length b).eval (.cons w (.cons (vector y) .nil))
  change (driftArgs W y a).append
    (point.append (.cons (fun _ => ε) .nil : Tuple Tensor [R0])) = _
  rw [show point = .cons (fun _ => (decodeChartBound b w).eval P y) .nil from
    chartBoundInput_eval length b w y P hL]
  rfl

theorem chartAmplitudeInputs_eval (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [CVec width,CVec n,Vec 3,R0]) (env : Tuple Tensor Γ)
    (w : Tensor (CVec width)) (V : Fin n → ℂ) (y : Space) (ε : ℝ) (P : ChartParams)
    (read : source.eval env = .cons w (.cons (fun i => V (i 0)) (.cons (vector y)
      (.cons (fun _ => ε) .nil))))
    (hL : P.L0 = readReal w length) :
    (chartAmplitudeInputs length b source).eval env =
      amplitudeArguments V ((decodeChartBound b w).eval P y) ε := by
  simp only [chartAmplitudeInputs,pipeMaps_eval,pairMaps_eval,read]
  let point := (chartBoundInput length b).eval (.cons w (.cons (vector y) .nil))
  change Tuple.cons (F := Tensor) (a := CVec n) (fun i => V (i 0))
    (point.append (.cons (fun _ => ε) .nil : Tuple Tensor [R0])) = _
  rw [show point = .cons (fun _ => (decodeChartBound b w).eval P y) .nil from
    chartBoundInput_eval length b w y P hL]
  rfl

private theorem reference_velocity (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (σ : ℝ) (y : Space) :
    (ShiftEnclosure.referenceField s).eval (.cons w (.cons (fun _ => 0)
      (.cons (fun _ => σ) (.cons (vector y) .nil)))) =
      .cons (vector (ShiftEnclosure.referenceAt s w σ y)) .nil := by
  let a := (ShiftEnclosure.referenceField s).eval (.cons w (.cons (fun _ => 0)
    (.cons (fun _ => σ) (.cons (vector y) .nil))))
  have one (a : Tuple Tensor [Vec 3]) : a = .cons (a.get .here) .nil := by
    cases a with | cons u tail => cases tail; rfl
  change a = _
  rw [one a]
  congr 1
  funext u
  change a.get .here u = a.get .here (vecCoord (u 0))
  have same : u = vecCoord (u 0) := by funext i; exact Fin.cases rfl (fun j => Fin.elim0 j) i
  exact congrArg (a.get .here) same

theorem referenceSpeedInputs_eval (s : ShiftEnclosure.Layout) (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [ShiftEnclosure.Data s,CVec width,R0,Vec 3,R0,R0]) (env : Tuple Tensor Γ)
    (shift : Tensor (ShiftEnclosure.Data s)) (w : Tensor (CVec width))
    (σ : ℝ) (y : Space) (a ε : ℝ) (P : ChartParams)
    (read : source.eval env = .cons shift (.cons w (.cons (fun _ => σ) (.cons (vector y)
      (.cons (fun _ => a) (.cons (fun _ => ε) .nil))))))
    (hL : P.L0 = readReal w length) :
    (referenceSpeedInputs s length b source).eval env =
      speedArgs (ShiftEnclosure.referenceAt s shift σ y) y a ((decodeChartBound b w).eval P y) ε := by
  unfold referenceSpeedInputs
  refine chartSpeedInputs_eval length b _ env w _ y a ε P ?_ hL
  simp only [pipeMaps_eval,pairMaps_eval,read]
  let query : Tuple Tensor [ShiftEnclosure.Data s,Vec s.chart.parameters,R0,Vec 3] :=
    .cons shift (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (vector y) .nil)))
  change Tuple.cons (F := Tensor) (a := CVec width) w (((ShiftEnclosure.referenceField s).eval query).append
    (.cons (vector y) (.cons (fun _ => a) (.cons (fun _ => ε) .nil)) : Tuple Tensor [Vec 3,R0,R0])) = _
  rw [show (ShiftEnclosure.referenceField s).eval query =
    .cons (vector (ShiftEnclosure.referenceAt s shift σ y)) .nil from reference_velocity s shift σ y]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure
