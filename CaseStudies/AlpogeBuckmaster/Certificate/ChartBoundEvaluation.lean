import Certificate.ChartBoundPoint
import Certificate.ChartStepLookup
import Certificate.InstanceDataWeightMirror

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode

private abbrev ChartQuery (s : StepBlock width) := s.Tables ++ [R0,R0,R0,R0,R0,R0]

private def boundQuery (length : Fin width) (b : ChartBoundLayout width) :
    TensorMap [CVec width,Vec 3] (ChartQuery b.step) :=
  let table : TensorMap [CVec width,Vec 3] [CVec width] := .ret (.cons .here .nil)
  (table.pipeMaps (InstanceDataWeightMirror.stepTables b.step)).pairMaps (boundCoordinates length b.origin)

/-- Evaluate a finite chart bound at a Cartesian point. Cell lookup uses the
same weak comparison at interior knots as the paper's cell index. -/
def chartBoundInput (length : Fin width) (b : ChartBoundLayout width) :
    TensorMap [CVec width,Vec 3] [R0] :=
  let upper : TensorMap (ChartQuery b.step) _ :=
    tensorMap [tk,xk,u,_l,_r,_z,t,x,_negX,_o] => yieldTensors [tk,xk,u,t,x]
  let lower : TensorMap (ChartQuery b.step) _ :=
    tensorMap [tk,xk,_u,l,_r,_z,t,_x,negX,_o] => yieldTensors [tk,xk,l,t,negX]
  let scalars : TensorMap (ChartQuery b.step) [R0,R0,R0,R0] :=
    tensorMap [_tk,_xk,_u,_l,r,z,t,_x,_negX,o] => yieldTensors [r,z,t,o]
  let lookup := stepLookup b.step.radial b.step.transverse
  (boundQuery length b).pipeMaps <| (scalars.pairMaps ((upper.pipeMaps lookup).pairMaps
    (lower.pipeMaps lookup))).pipeMaps (combineChartBound b.tPower b.step.decay)

end AlpogeBuckmaster.Translation.WeightEnclosure
