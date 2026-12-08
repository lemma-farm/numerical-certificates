import Translation.CoefficientEnclosureWeights
import Translation.WeightDerivativeTables

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.Instance
open NumericalCertificates RealNode ComplexNode
open WeightEnclosure (BoundLayout decodeWeights decodeChartBound packedSelectedCell
  packedSelectedCell_eval withWeightBounds)
noncomputable section

/-- Read the piece scalars from the polynomial tables and the speed arrays
from the Cartesian chart-bound programs on the shared packed witness. -/
def sampledPieces (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (ef : Fin e → ℝ) (mf : Fin m → ℝ) : PieceWeights (Fin c) e m :=
  let W := decodeWeights s w
  let M := W.pieces ef mf (fun i => chartSample s.length (b.epsSpeed i) w)
    (fun i => chartSample s.length (b.muSpeed i) w)
  { M with
    convD := fun i y => (packedSelectedCell W.chart (s.strain i) w 0 y).value y
    convZ := fun i y => (packedSelectedCell W.chart (s.vorticity i) w 0 y).value y
    epsP := fun i => { M.epsP i with
      wt := fun y => (packedSelectedCell W.chart (s.eps i).weight w 1 y).value y }
    muP := fun i => { M.muP i with
      wt := fun y => (packedSelectedCell W.chart (s.mu i).weight w 2 y).value y } }

theorem sampledPieces_eq (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (ef : Fin e → ℝ) (mf : Fin m → ℝ) :
    let W := decodeWeights s w
    sampledPieces s b w ef mf = W.pieces ef mf
      (fun i => (decodeChartBound (b.epsSpeed i) w).eval W.chart)
      (fun i => (decodeChartBound (b.muSpeed i) w).eval W.chart) := by
  intro W
  have hL : W.chart.L0 = (w (vecCoord s.length)).re := rfl
  have speed (row : WeightEnclosure.ChartBoundLayout width) :
      chartSample s.length row w = (decodeChartBound row w).eval W.chart :=
    funext (chartSample_eq s.length row w W.chart hL)
  simp only [sampledPieces, packedSelectedCell_eval, speed]
  rfl

def sampledPointData (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ) : PointData e m :=
  exactPointData (sampledPieces s b w (ef q) (mf q)) (D.cert.period q)
    (sampledBounds s.length b w (decodeWeights s w).chart) D.cert.weightFn D.azimuthOrder ι p

theorem sampledPointData_eq (s : WeightEnclosure.Layout width c e m) (b : BoundLayout width e m)
    (w : Tensor (CVec width)) (D : CellLayerData k (Fin c) e m)
    (ef : (Fin k → ℝ) → Fin e → ℝ) (mf : (Fin k → ℝ) → Fin m → ℝ)
    (q : Fin k → ℝ) (ι : ℤ × ℤ) (p : ℝ × ℝ) :
    let V := withWeightBounds s b w D ef mf
    sampledPointData s b w D ef mf q ι p =
      exactPointData (V.pieces q) (V.cert.period q) (V.bounds q) V.cert.weightFn V.azimuthOrder ι p := by
  intro V
  have hL : (decodeWeights s w).chart.L0 = (w (vecCoord s.length)).re := rfl
  simp only [sampledPointData, sampledPieces_eq, sampledBounds_eq s.length b w _ hL]
  rfl

end
end AlpogeBuckmaster.Translation.CoefficientEnclosure
