import Certificate.ProfileField
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.PressureKey
open NumericalCertificates RealNode ProfileKey
open private slice stepInputs moved from Certificate.ProfileKey
open private inputRefs from NumericalCertificates.DSL

structure Key where
  azimuth : ℤ
  timeLabel : ℤ
  phaseIndex : ℤ
  lowOrder : ℕ
  highOrder : ℕ
  axisOrder : ℕ

private def Key.phaseKey (k : Key) : ProfileKey.Key :=
  ⟨k.azimuth,k.timeLabel,k.phaseIndex,0,0⟩

private abbrev phaseLayout (c : ProfileField.Chart) (t x : JetSpline.Axis)
    (ht : 1 ≤ t.order) (hx : 1 ≤ x.order) : Layout :=
  ⟨⟨t,x,t,x,ht,hx,ht,hx⟩,c.stepCells,c.stepDegree,c.parameters⟩

private abbrev Inputs (s : Layout) (t x : JetSpline.Axis) (n : ℕ) :=
  [Vec n,JetSpline.Data t x,Vec s.parameters,R0,Vec 3]

private def chartInputs (s : Layout) (t x : JetSpline.Axis) :
    TensorMap (Inputs s t x n) [ProfileKey.Data s,Vec s.parameters,R0,Vec 3] :=
  tensorMap [w,_a,q,σ,y] =>
    letTensor header : ProfileKey.Data s := slice w 0;
    yieldTensors [header,q,σ,y]

private def phaseMap (s : Layout) (k : Key) : TensorMap (Prepared s) [C0,R0] :=
  pipeMaps (pairMaps (pipeMaps (stepInputs s) (StepPhase.evaluate s.stepCells s.stepDegree))
    (basePhase s k.phaseKey)) (moved k.phaseKey)

private def pressureParts (s : Layout) (t x : JetSpline.Axis)
    (ht : 1 ≤ t.order) (hx : 1 ≤ x.order) (phase : TensorMap (Prepared s) [C0,R0]) :
    TensorMap (JetSpline.Data t x :: Prepared s) [C3,C0,R0,R0,R0] :=
  let tSlot : Slot (JetSpline.Data t x :: Prepared s) R0 := .next (.next .here)
  let xSlot : Slot (JetSpline.Data t x :: Prepared s) R0 := .next (.next (.next .here))
  let jetArgs : TensorMap (JetSpline.Data t x :: Prepared s) [JetSpline.Data t x,R0,R0] :=
    .ret (.cons .here (.cons tSlot (.cons xSlot .nil)))
  let phaseArgs : TensorMap (JetSpline.Data t x :: Prepared s) (Prepared s) :=
    .ret (TensorMap.renameRefs (fun i => .next i) (inputRefs (Prepared s)))
  let coords : TensorMap (JetSpline.Data t x :: Prepared s) [R0,R0] :=
    .ret (.cons tSlot (.cons xSlot .nil))
  pairMaps (pipeMaps jetArgs (JetSpline.firstJet t x ht hx))
    (pairMaps (pipeMaps phaseArgs phase) coords)

private def contract (k : Key) : TensorMap [C3,C0,R0,R0,R0] [C0] :=
  tensorMap [jet,phase,_slope,t,x] =>
    letTensor out : C0 := ∑ᵀ over [jet[j] as a,phase,t,x] =>
      phase * Expr.toComplex (δ[j, 0] * t^(k.lowOrder) * (1-t)^(k.highOrder) *
        ((1 : Expr _ .real)-x^2)^(k.axisOrder)) * a;
    yieldTensors [out]

/-- The field tensor supplies the shared chart and phase header. The independent
pressure spline supplies all amplitude coefficients. -/
def evaluate (c : ProfileField.Chart) (t x : JetSpline.Axis)
    (ht : 1 ≤ t.order) (hx : 1 ≤ x.order) (k : Key) :
    TensorMap [Vec n,JetSpline.Data t x,Vec c.parameters,R0,Vec 3] [C0] :=
  let s := phaseLayout c t x ht hx
  let keep : TensorMap (Inputs s t x n) [JetSpline.Data t x] :=
    tensorMap [_w,a,_q,_σ,_y] => yieldTensors [a]
  let prepared := pipeMaps (chartInputs s t x) (prepare s)
  pipeMaps (pairMaps keep prepared) (pipeMaps (pressureParts s t x ht hx (phaseMap s k)) (contract k))

end AlpogeBuckmaster.Translation.PressureKey
