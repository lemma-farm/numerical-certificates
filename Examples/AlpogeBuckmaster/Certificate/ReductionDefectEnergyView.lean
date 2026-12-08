import Certificate.ReductionDefectEnergy
import Certificate.ReductionStiffOffset
import Certificate.OffsetEnclosureSpatial

namespace AlpogeBuckmaster.Translation.ReductionDefectEnergy

open NumericalCertificates RealNode
open ReductionAdjoint (Layout)
open private dataMap from Certificate.AppendBlock
open private inputRefs liftRefs from NumericalCertificates.DSL

/-- The derivative program reads the original linked reduction stored before
the appended scalar budgets, energy heights and secant data. -/
def reductionInput (s : Layout n) :
    TensorMap [ReductionScalarBudgets.Data s] [ReductionCandidate.Data s.base.base] :=
  let a := ReductionScalars.width s
  let k := ActuatorEnergyCandidate.arity (ReductionScalars.shape s)
  (AppendBlock.prefixMap (ReductionScalarBudgets.prefixWidth s) 2).pipeMaps <|
    (AppendBlock.prefixMap (a+k) 8).pipeMaps <|
      (AppendBlock.prefixMap a k).pipeMaps (ReductionStiffOffset.reductionView s)

def defectProgram (s : Layout n) : Eval s :=
  let query := [Vec (parameters s),R0,Vec 3]
  let args := (dataMap (reductionInput s) query).pairMaps (.ret (liftRefs _ (inputRefs query)))
  args.pipeMaps (OffsetEnclosure.defectProgram s.base.base)

end AlpogeBuckmaster.Translation.ReductionDefectEnergy
