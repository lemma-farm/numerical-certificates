import Certificate.AdjointDefectDualLimit
import Certificate.AdjointDefectSecantSamples

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode
noncomputable section

def parameterMoveAxis (i : Fin 3) (P : TensorTy) (k : ℕ) :
    TensorMap (ParameterSecantQuery P k) [P,Vec k,R0,Vec 3] :=
  let point : TensorMap (ParameterSecantQuery P k) (SecantQuery P) :=
    tensorMap [w,_q,σ,y,h] => yieldTensors [w,σ,y,h]
  let q : TensorMap (ParameterSecantQuery P k) [Vec k] :=
    tensorMap [_w,q,_σ,_y,_h] => yieldTensors [q]
  let order : TensorMap [P,R0,Vec 3,Vec k] [P,Vec k,R0,Vec 3] :=
    tensorMap [w,σ,y,q] => yieldTensors [w,q,σ,y]
  (((point.pipeMaps (moveAxis i P)).pairMaps q).pipeMaps order)

def parameterFieldSecants (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3]) :
    TensorMap (ParameterSecantQuery P k) [Mat 3 3] :=
  let base : TensorMap (ParameterSecantQuery P k) [P,Vec k,R0,Vec 3] :=
    tensorMap [w,q,σ,y,_h] => yieldTensors [w,q,σ,y]
  let step : TensorMap (ParameterSecantQuery P k) [R0] := tensorMap [_w,_q,_σ,_y,h] => yieldTensors [h]
  ((((base.pipeMaps f).pairMaps ((parameterMoveAxis 0 P k).pipeMaps f)).pairMaps
    (((parameterMoveAxis 1 P k).pipeMaps f).pairMaps ((parameterMoveAxis 2 P k).pipeMaps f))).pairMaps step)
      |>.pipeMaps secantColumns

/-- Evaluate the adjoint at the original point and transpose the three
Cartesian tangent differences against it. The parameter q is a raw query
tensor and is kept fixed for all four samples. -/
def freeProfileSecants (f : TensorMap [P,Vec k,R0,Vec 3] [Vec 3])
    (z : TensorMap [P,Vec k,R0,Vec 3] [Vec 3]) :
    TensorMap (ParameterSecantQuery P k) [Vec 3] :=
  let point : TensorMap (ParameterSecantQuery P k) [P,Vec k,R0,Vec 3] :=
    tensorMap [w,q,σ,y,_h] => yieldTensors [w,q,σ,y]
  ((parameterFieldSecants f).pairMaps (point.pipeMaps z)).pipeMaps transposeVector

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
