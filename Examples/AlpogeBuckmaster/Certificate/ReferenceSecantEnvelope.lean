import Certificate.FourierReferenceSecant

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode WeightEnclosure

private def secantEnvelopeSource (m : TensorMap [Q,R0,Vec 3,R0] [CVec n])
    (query : TensorMap Γ [Q,R0,Vec 3,R0,R0,R0]) (table : TensorMap Γ [CVec width]) :
    TensorMap Γ [CVec width,CVec n,Vec 3,R0,R0,R0] :=
  let point : TensorMap [Q,R0,Vec 3,R0,R0,R0] [Q,R0,Vec 3,R0] :=
    tensorMap [data,σ,y,h,_curvature,_ε] => yieldTensors [data,σ,y,h]
  let tail : TensorMap [Q,R0,Vec 3,R0,R0,R0] [Vec 3,R0,R0,R0] :=
    tensorMap [_data,_σ,y,h,curvature,ε] => yieldTensors [y,h,curvature,ε]
  table.pairMaps (query.pipeMaps ((point.pipeMaps m).pairMaps tail))

/-- Test a stencil from the same candidate, physical query and chart envelope.
The source supplies the step, its local curvature allowance and slack. -/
def secantEnvelopeCheck (m : TensorMap [Q,R0,Vec 3,R0] [CVec n])
    (length : Fin width) (b : ChartBoundLayout width)
    (query : TensorMap (P :: T) [Q,R0,Vec 3,R0,R0,R0]) (table : TensorMap (P :: T) [CVec width]) : Region P T :=
  secantAmplitudeCheck n (chartSecantInputs length b (secantEnvelopeSource m query table))

end AlpogeBuckmaster.Translation.FourierReference
