import Certificate.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode

/-- A pair of field values and positions contributes a squared Lipschitz test. -/
def lipschitzMargin : TensorMap [Vec 3,Vec 3,R0,R0] [R0] :=
  tensorMap [positionDiff,fieldDiff,L,ε] =>
    letTensor dist : R0 := ShiftEnclosure.normSq positionDiff;
    letTensor delta : R0 := ShiftEnclosure.normSq fieldDiff;
    letTensor margin : R0 := ∑ᵀ over [L,dist,delta,ε] => L^2*dist-delta+ε;
    yieldTensors [margin]

abbrev PairQuery (P : TensorTy) := [P,R0,Vec 3,Vec 3,R0,R0]

def subtractSample : TensorMap [Vec 3,Vec 3] [Vec 3] :=
  tensorMap [x,y] =>
    letTensor d : Vec 3 := ShiftEnclosure.differenceStep x y;
    yieldTensors [d]

/-- Two evaluations of one packed field at the same time, followed by the
Lipschitz residual on their exact difference. -/
def pointLipschitz (field : TensorMap [P,R0,Vec 3] [Vec 3]) : TensorMap (PairQuery P) [R0] :=
  let p : TensorMap (PairQuery P) [Vec 3,Vec 3] := tensorMap [_w,_σ,x,y,_l,_ε] => yieldTensors [x,y]
  let l : TensorMap (PairQuery P) [P,R0,Vec 3] := tensorMap [w,σ,x,_y,_L,_ε] => yieldTensors [w,σ,x]
  let r : TensorMap (PairQuery P) [P,R0,Vec 3] := tensorMap [w,σ,_x,y,_L,_ε] => yieldTensors [w,σ,y]
  let caps : TensorMap (PairQuery P) [R0,R0] := tensorMap [_w,_σ,_x,_y,L,ε] => yieldTensors [L,ε]
  let dist := p.pipeMaps subtractSample
  let value := ((l.pipeMaps field).pairMaps (r.pipeMaps field)).pipeMaps subtractSample
  ((dist.pairMaps value).pairMaps caps).pipeMaps lipschitzMargin

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
