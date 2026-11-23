import Certificate.DefectBudgetCandidate
import Certificate.ReductionScalars

namespace AlpogeBuckmaster.Translation.ReductionScalarBudgets
open NumericalCertificates

abbrev prefixWidth (s : ReductionAdjoint.Layout n) :=
  ReductionScalars.width s + ActuatorEnergyCandidate.arity (ReductionScalars.shape s) + 8

abbrev Data (s : ReductionAdjoint.Layout n) := DefectBudgetCandidate.Data (prefixWidth s)
abbrev Tests (s : ReductionAdjoint.Layout n) := ReductionScalars.Tests s

/-- Every budget reads the same shape and shift tables as the reduction and energy tests. -/
def shapeView (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionScalars.Data s] [ShapeCandidate.Data (ReductionScalars.shape s)] :=
  (AppendBlock.prefixMap _ 8).pipeMaps (ActuatorEnergyCandidate.shapeInput _ (ReductionScalars.shapeInput s))

def certificate (s : ReductionAdjoint.Layout n) : Certificate (Data s) (Tests s) :=
  DefectBudgetCandidate.extend (ReductionScalars.shape s) (shapeView s) (ReductionScalars.certificate s)

end AlpogeBuckmaster.Translation.ReductionScalarBudgets
