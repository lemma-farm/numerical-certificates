import Certificate.AdjointInclusionCandidate
import Certificate.ReductionActuatorPairing
import Certificate.OffsetEnclosureSum

namespace AlpogeBuckmaster.Translation.AdjointInclusionCandidate

open NumericalCertificates RealNode

/-- Read all certified component caps of one active adjoint row. -/
def pairCaps (s : ReductionAdjoint.Layout n) (degree : ℕ) (j : Fin (ReductionActuatorPairing.count s)) :
    TensorMap [ReductionActuatorPairing.Data s degree] [Vec (ReductionActuatorPairing.count s)] :=
  let k := ReductionActuatorPairing.count s
  (AppendBlock.suffixMap (ReductionActuatorPairing.width s) (ReductionActuatorPairing.blockWidth s degree)).pipeMaps
    (tensorMap [w] =>
      letTensor caps : Vec k := ∑ᵀ (i) over [w[a] as x] =>
        δ[a, (.integer (j.val*k) + i) * .integer (2+degree)] * x;
      yieldTensors [caps])

/-- Read the same quadratic charge that the adjoint enclosure installs. -/
def quadraticCharge (s : ReductionAdjoint.Layout n) (j : Fin (ReductionActuatorPairing.count s)) :
    TensorMap [ReductionAdjoint.Data s] [R0] :=
  let z := ReductionAdjoint.enclosure s
  (AppendBlock.suffixMap (ReductionAdjoint.width s) (AdjointEnclosure.blockWidth z)).pipeMaps
    (tensorMap [w] =>
      letTensor cap : R0 := ShiftEnclosure.readAt w (AdjointEnclosure.count z + j.val);
      yieldTensors [cap])

def coordinate {k : ℕ} (j : Fin k) : TensorMap [Vec k] [R0] :=
  tensorMap [w] =>
    letTensor value : R0 := ShiftEnclosure.readAt w j.val;
    yieldTensors [value]

end AlpogeBuckmaster.Translation.AdjointInclusionCandidate
