import Certificate.FourierReference
import Certificate.WeightEnclosureChart

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode WeightEnclosure
open InstantiationCandidate (Layout)

private def amplitudeSource (s : Layout n) (ξ : ℤ × ℤ)
    (query : TensorMap Γ [ReferenceInstantiation.Data s,R0,Vec 3,R0])
    (table : TensorMap Γ [CVec width]) : TensorMap Γ [CVec width,CVec 3,Vec 3,R0] :=
  let point : TensorMap [ReferenceInstantiation.Data s,R0,Vec 3,R0] [ReferenceInstantiation.Data s,R0,Vec 3] :=
    tensorMap [w,σ,y,_ε] => yieldTensors [w,σ,y]
  let tail : TensorMap [ReferenceInstantiation.Data s,R0,Vec 3,R0] [Vec 3,R0] :=
    tensorMap [_w,_σ,y,ε] => yieldTensors [y,ε]
  table.pairMaps (query.pipeMaps ((point.pipeMaps (referenceVelocityMap s ξ)).pairMaps tail))

/-- Compare the full complex coefficient with the decoded envelope at its
Cartesian query point using the ordinary reference from the shared candidate. -/
def referenceVelocityAmplitudeCheck (s : Layout n) (ξ : ℤ × ℤ)
    (length : Fin width) (b : ChartBoundLayout width)
    (query : TensorMap (P :: T) [ReferenceInstantiation.Data s,R0,Vec 3,R0])
    (table : TensorMap (P :: T) [CVec width]) : Region P T :=
  amplitudeCheck 3 (chartAmplitudeInputs length b (amplitudeSource s ξ query table))

end AlpogeBuckmaster.Translation.FourierReference
