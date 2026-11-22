import Certificate.StepSlopeBound
import Certificate.ProfileField

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode

/-- The integration length outside the certified zero core, divided by the
core radius. The input is the upper squared radius of the query interval. -/
def integralScale (n d : ℕ) : TensorMap [Data n d,R0] [R0] :=
  tensorMap [w,s] =>
    letTensor L : R0 := lengthSlot (n:=n) (d:=d) w;
    letTensor knots : Vec (n+3) := knotsSlot (n:=n) (d:=d) w;
    letTensor edge : R0 := ∑ᵀ over [knots[j]] => δ[j,1]*knots;
    letTensor core : R0 := ∑ᵀ over [L,edge] => L*edge;
    letTensor scale : R0 := ∑ᵀ over [core,s] =>
      let h := Expr.sqrt s-core
      (h+|h|)/(2*core);
    yieldTensors [scale]

/-- Bounding every output by a common cap encloses the moving-phase integral
throughout the query interval. All entries use the same finite profile data. -/
def integralBounds (n d : ℕ) : TensorMap [Data n d,R0] [Vec (n+2)] :=
  let data : TensorMap [Data n d,R0] [Data n d] := tensorMap [w,_s] => yieldTensors [w]
  let bounds := TensorMap.pipeMaps data (slopeBounds n d)
  let scale : TensorMap [Vec (n+2),R0] [Vec (n+2)] := tensorMap [v,factor] =>
    letTensor b : Vec (n+2) := ∑ᵀ (i) over [v[i],factor] => v*factor;
    yieldTensors [b]
  TensorMap.pipeMaps (TensorMap.pairMaps bounds (integralScale n d)) scale

end AlpogeBuckmaster.Translation.StepPhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode

/-- Read the moving-phase enclosure directly from the shared field header. -/
def integralBounds (c : Chart) (rs : List Member) :
    TensorMap [Data c rs,R0] [Vec (c.stepCells+2)] :=
  TensorMap.pipeMaps (stepArgs c rs) (StepPhase.integralBounds c.stepCells c.stepDegree)

end AlpogeBuckmaster.Translation.ProfileField
