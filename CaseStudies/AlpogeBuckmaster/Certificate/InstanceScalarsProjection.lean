import Certificate.InstanceScalars

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates ComplexNode
open InstanceData.Reduction (Layout)

private def removeMiddle (a extra k : ℕ) : TensorMap [CVec (a+extra+k)] [CVec (a+k)] :=
  tensorMap [w] =>
    letTensor v : CVec (a+k) := ∑ᵀ (i) over [w[j] as z] =>
      δ[j,i + (1 - ProfileField.before i a (a+k)) * .integer extra] * z;
    yieldTensors [v]

/-- Drop the model and weight tables between the reduction prefix and the shared scalar suffixes. -/
def projection (s : Layout n width c e m) :
    TensorMap [Data s] [ReductionScalars.Data s.base] :=
  removeMiddle (ReductionScalars.width s.base)
    (InstanceData.ReductionView.appendedWidth s.base s.model width)
    (ActuatorEnergyCandidate.arity (shape s) + 8)

end AlpogeBuckmaster.Translation.InstanceScalars
