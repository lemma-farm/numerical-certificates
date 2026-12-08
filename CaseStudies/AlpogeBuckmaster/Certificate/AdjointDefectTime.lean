import Certificate.AdjointDefectDensity
import Certificate.AdjointShape
import Certificate.ProfileTime

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode

def adjointTimeArgs (s : AdjointShape.Layout k) (j : Fin k) :
    TensorMap [AdjointShape.Data s,Vec k,R0,Vec 3]
      [ProfileField.Data s.chart (s.members j),Vec s.chart.parameters,R0,Vec 3] :=
  tensorMap [w,_q,σ,y] =>
    letTensor field : ProfileField.Data s.chart (s.members j) :=
      AdjointShape.fieldView s.chart (s.members j) (s.offset j) w;
    letTensor zero : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
    yieldTensors [field,zero,σ,y]

/-- The weighted time density differentiates the actual packed adjoint field.
The parameter query is ignored because the adjoint field is fixed. -/
def adjointTimeDensity (s : AdjointShape.Layout k) (j : Fin k) :
    TensorMap [AdjointShape.Data s,Vec k,R0,Vec 3] [R0] :=
  let point : TensorMap [AdjointShape.Data s,Vec k,R0,Vec 3] [Vec 3] :=
    tensorMap [_w,_q,_σ,y] => yieldTensors [y]
  (point.pairMaps ((adjointTimeArgs s j).pipeMaps (ProfileTime.evaluate s.chart (s.members j)))).pipeMaps
    weightedDensity

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
