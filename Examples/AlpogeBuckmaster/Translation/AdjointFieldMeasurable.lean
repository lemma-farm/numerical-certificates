import Auxiliary.AdjointEnclosureField
import Translation.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation MeasureTheory
noncomputable section

/-- The original adjoint, evaluated in its decoded common chart, is jointly
measurable in normalized time and Cartesian position. -/
theorem adjoint_measurable (s : AdjointShape.Layout k) (w : Tensor (AdjointShape.Data s)) (i : Fin k)
    (agree : ProfileField.AgreesWithPaper s.chart (s.members i) (AdjointShape.fieldData s w i)) :
    Measurable (fun z : ℝ × Space =>
      shapeInfoField (AdjointShape.decode s w).params ((AdjointShape.decode s w).field i) z.1 z.2) := by
  let a := AdjointShape.fieldData s w i
  let f := ProfileField.evaluate s.chart (s.members i)
  have h := AdjointDefectEnclosure.vectorProgram_measurable f a (fun _ => 0)
  convert h using 1
  funext z
  ext j
  exact (adjoint_evaluate s w i agree z.1 z.2 j).symm

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
