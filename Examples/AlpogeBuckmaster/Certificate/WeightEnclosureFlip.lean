import Certificate.WeightEnclosureBounds
import Certificate.InstanceDataWeightMirror

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates ComplexNode

def chartBoundOrigin (a : ChartBoundLayout width) : TensorMap [CVec width] [R0] :=
  tensorMap [w] =>
    letTensor v : R0 := CellRows.endpoint w a.origin;
    yieldTensors [v]

/-- Reflection exchanges the two coefficient tables and retains the mesh,
decay, radial power and value at the origin. -/
def chartBoundFlipCheck (a b : ChartBoundLayout width) : Region (CVec width) Tests :=
  if a.tPower = b.tPower then
    (InstanceDataWeightMirror.stepCheck a.step b.step).inter
      (InstanceDataWeightMirror.equalityCheck (chartBoundOrigin a) (chartBoundOrigin b))
  else InstanceDataWeightMirror.reject _

end AlpogeBuckmaster.Translation.WeightEnclosure
