import Certificate.RealRowGram
import Certificate.DefectRowsSharedInputs

namespace AlpogeBuckmaster.Translation.RealRowGramProgram
open NumericalCertificates

/-- Read the real Gram matrix from the same budget prefix used by the
mesh, row scale, and generator evaluator. -/
def reductionGram (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionScalarBudgets.Data s] [Result (ReductionScalars.shape s).rowShift.rows] :=
  (DefectRows.budgetRowInput s).pipeMaps (gram (ReductionScalars.shape s).rowShift.rows)

end AlpogeBuckmaster.Translation.RealRowGramProgram
