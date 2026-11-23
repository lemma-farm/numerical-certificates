import Certificate.AdjointDefectSecantSamples
import Certificate.PotentialCylEval

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode

private def repeatScalar : TensorMap [R0] [Vec 3] :=
  tensorMap [x] =>
    letTensor out : Vec 3 := ∑ᵀ (_i) over [x] => x;
    yieldTensors [out]

private def diagonal : TensorMap [Mat 3 3] [Vec 3] :=
  tensorMap [m] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [m[i,i] as x] => x;
    yieldTensors [out]

/-- The three coordinate differences of the actual packed pressure. -/
def pressureGradientSecant (f : TensorMap [P,R0,Vec 3] [R0]) : TensorMap (SecantQuery P) [Vec 3] :=
  (fieldSecants (f.pipeMaps repeatScalar)).pipeMaps diagonal

private def reverseStep (P : TensorTy) : TensorMap (SecantQuery P) (SecantQuery P) :=
  tensorMap [w,σ,y,h] =>
    letTensor rev : R0 := ∑ᵀ over [h] => -h;
    yieldTensors [w,σ,y,rev]

private def centralSecond : TensorMap [Vec 3,Vec 3,Vec 3,R0] [Vec 3] :=
  tensorMap [pos,base,neg,h] =>
    letTensor out : Vec 3 := ∑ᵀ (i) over [pos[i] as p,base[i] as b,neg[i] as n,h] =>
      (p - 2*b + n)/h^2;
    yieldTensors [out]

private def secantBase (P : TensorTy) : TensorMap (SecantQuery P) [P,R0,Vec 3] :=
  tensorMap [w,σ,y,_h] => yieldTensors [w,σ,y]

private def secantStep (P : TensorTy) : TensorMap (SecantQuery P) [R0] :=
  tensorMap [_w,_σ,_y,h] => yieldTensors [h]

private def axisSecond (f : TensorMap [P,R0,Vec 3] [Vec 3]) (i : Fin 3) :
    TensorMap (SecantQuery P) [Vec 3] :=
  let forward := (moveAxis i P).pipeMaps f
  let backward := ((reverseStep P).pipeMaps (moveAxis i P)).pipeMaps f
  (((forward.pairMaps ((secantBase P).pipeMaps f)).pairMaps backward).pairMaps (secantStep P)).pipeMaps centralSecond

/-- Sum all three centred second differences on the original Cartesian
potential. Both displaced samples read the same field and packed data. -/
def laplacianSecant (f : TensorMap [P,R0,Vec 3] [Vec 3]) : TensorMap (SecantQuery P) [Vec 3] :=
  PotentialEvaluation.sumVectors (axisSecond f) (List.finRange 3)

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
