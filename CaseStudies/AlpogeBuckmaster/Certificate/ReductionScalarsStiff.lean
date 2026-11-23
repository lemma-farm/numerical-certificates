import Certificate.ReductionScalars
import Certificate.ReductionStiffOffset

namespace AlpogeBuckmaster.Translation.ReductionScalarsStiff

open NumericalCertificates

/-- Read the reduction before the actuator energy and nontriviality suffixes. -/
def reductionInput (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionScalars.Data s] [ReductionCandidate.Data s.base.base] :=
  let width := ReductionScalars.width s
  let k := ActuatorEnergyCandidate.arity (ReductionScalars.shape s)
  (AppendBlock.prefixMap (width+k) 8).pipeMaps <|
    (AppendBlock.prefixMap width k).pipeMaps (ReductionStiffOffset.reductionView s)

def certificate (s : ReductionAdjoint.Layout n) :
    Certificate (ReductionScalars.Data s) (ReductionScalars.Tests s) :=
  ReductionStiffOffset.extend s.base.base (reductionInput s) (ReductionScalars.certificate s)

end AlpogeBuckmaster.Translation.ReductionScalarsStiff
