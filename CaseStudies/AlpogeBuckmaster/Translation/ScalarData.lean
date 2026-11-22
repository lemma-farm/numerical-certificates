import Claims
import Certificate.ScalarCertificate

namespace AlpogeBuckmaster.Translation
open NumericalCertificates
noncomputable section

/-- Read the scalar block from the same candidate used by the paper checklist.
In particular the mode coefficient is read at the zero parameter. -/
def ScalarField.value (s : Inputs) : ScalarField → ℝ
  | .weight => s.D.cert.weight
  | .weightMax => s.D.cert.weightMax
  | .multiplierWeight => s.D.cert.multiplierWeight
  | .coerciveL2 => s.D.cert.coerciveL2
  | .coercivePin => s.D.cert.coercivePin
  | .rowBound => s.D.cert.rowBound
  | .gapSize => s.D.cert.gapSize
  | .formShift => s.D.cert.formShift
  | .coerciveTotal => s.D.cert.coerciveTotal
  | .actuatorBound => s.D.cert.actuatorBound
  | .modelFormBound => s.D.cert.modelFormBound
  | .formBound => s.D.cert.formBound
  | .sizeBound => s.D.cert.sizeBound
  | .supBound => s.D.cert.supBound
  | .twist => s.D.cert.twist
  | .periodMax => s.D.cert.periodMax
  | .defectMax => s.D.cert.defectMax
  | .stiffNorm => s.D.cert.stiffNorm
  | .stiffOffset => s.D.cert.stiffOffset
  | .stiffRadius => s.D.cert.stiffRadius
  | .epsSup => s.N.epsSup
  | .epsGradSup => s.N.epsGradSup
  | .ratio => s.N.ratio
  | .coercivity => s.D.coercivity
  | .pinWeight => s.D.pinWeight
  | .cMu => (s.D.pieces 0).cμ
  | .centreSup => s.B.shift.centreSup
  | .centreGrad => s.B.shift.centreGrad
  | .boxSup => s.B.shift.boxSup
  | .boxGrad => s.B.shift.boxGrad
  | .rowWeightMax => s.X.rowWeightMax

private def columns : Array ScalarField := #[
  .weight, .weightMax, .multiplierWeight, .coerciveL2, .coercivePin,
  .rowBound, .gapSize, .formShift, .coerciveTotal, .actuatorBound,
  .modelFormBound, .formBound, .sizeBound, .supBound, .twist,
  .periodMax, .defectMax, .stiffNorm, .stiffOffset, .stiffRadius,
  .epsSup, .epsGradSup, .ratio, .coercivity, .pinWeight,
  .cMu, .centreSup, .centreGrad, .boxSup, .boxGrad,
  .rowWeightMax]

def encodeScalars (s : Inputs) : Tensor ScalarWitness := fun o =>
  let i : Fin scalarWidth := o 0
  (columns[i.val]'(by change i.val < 31; exact i.isLt)).value s

/-- The encoder and the DSL reads use the same column numbering. -/
theorem encodeScalars_at (s : Inputs) (f : ScalarField) (o : Coord ScalarWitness.shape)
    (h : (o 0).val = f.column) : encodeScalars s o = f.value s := by
  unfold encodeScalars
  cases f <;> simp_all [columns, ScalarField.column]

end
end AlpogeBuckmaster.Translation
