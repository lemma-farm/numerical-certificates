import Certificate.ReductionDefectEnergy
import Certificate.ReductionActuatorPairing

namespace AlpogeBuckmaster.Translation.ReductionDefectPairing

open NumericalCertificates
open ReductionAdjoint (Layout)

abbrev width (s : Layout n) := ReductionDefectEnergy.prefixWidth s + (ReductionDefectEnergy.m s + 2)
abbrev Data (s : Layout n) (degree : ℕ) := ReductionActuatorPairing.ParentData s degree (width s)
abbrev Tests (s : Layout n) := ReductionDefectEnergy.Tests s

def reductionInput (s : Layout n) :
    TensorMap [ReductionDefectEnergy.Data s] [ReductionAdjoint.Data s] :=
  let a := ReductionScalars.width s
  let k := ActuatorEnergyCandidate.arity (ReductionScalars.shape s)
  (ReductionDefectEnergy.baseInput s).pipeMaps <|
    (AppendBlock.prefixMap (ReductionScalarBudgets.prefixWidth s) 2).pipeMaps <|
    (AppendBlock.prefixMap (a+k) 8).pipeMaps <| AppendBlock.prefixMap a k

/-- Pair the exact actuators and adjoints of the reduction while retaining
the scalar, secant, energy and defect tests on the common prefix. -/
def certificate (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree : ℕ) :
    Certificate (Data s degree) (Tests s) :=
  ReductionActuatorPairing.extendOn s degree (reductionInput s) (ReductionDefectEnergy.certificate s eval)

end AlpogeBuckmaster.Translation.ReductionDefectPairing
