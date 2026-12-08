import Certificate.DefectRowsGeneratorProgram
import Certificate.DefectRowsSharedInputs
import Certificate.RealRowGramReduction
import Certificate.ReductionDefectRowsPacked

namespace AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
open NumericalCertificates RealNode
open ReductionAdjoint (Layout)
open ReductionDefectEnergy (parameters)

abbrev rowLayout (s : Layout n) := (ReductionScalars.shape s).rowShift.rows
abbrev rowCount (s : Layout n) := Fintype.card (RowFamily.RowIndex (rowLayout s))

def nativeLayout (s : Layout n) (eval : ReductionDefectEnergy.Eval s) :
    DefectRowsPacked.Layout (ReductionScalarBudgets.Data s) (parameters s) (rowCount s) where
  gram := RealRowGramProgram.reductionGram s
  radius := DefectRows.budgetMeshRadiusProgram s
  scale := DefectRows.budgetRowScaleProgram s
  bound := DefectRows.budgetRowBoundProgram s
  defect := eval
  generator := DefectRowsGeneratorProgram.fromRowData (rowLayout s) (DefectRows.budgetRowInput s)

/-- A single passing reduction witness supplies the normalized row residuals. -/
def nativeCertificate (s : Layout n) (eval : ReductionDefectEnergy.Eval s) (degree terms : ℕ) :=
  certificate s eval degree terms (nativeLayout s eval)

end AlpogeBuckmaster.Translation.ReductionDefectRowsPacked
