import Claims
import Certificate.ScalarCertificate

namespace AlpogeBuckmaster.Translation
open NumericalCertificates Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

/-- Read the scalar block from the same candidate used by the paper checklist.
In particular the mode coefficient is read at the zero parameter. -/
def ScalarField.valueOf (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) : ScalarField → ℝ
  | .weight => D.cert.weight
  | .weightMax => D.cert.weightMax
  | .multiplierWeight => D.cert.multiplierWeight
  | .coerciveL2 => D.cert.coerciveL2
  | .coercivePin => D.cert.coercivePin
  | .rowBound => D.cert.rowBound
  | .gapSize => D.cert.gapSize
  | .formShift => D.cert.formShift
  | .coerciveTotal => D.cert.coerciveTotal
  | .actuatorBound => D.cert.actuatorBound
  | .modelFormBound => D.cert.modelFormBound
  | .formBound => D.cert.formBound
  | .sizeBound => D.cert.sizeBound
  | .supBound => D.cert.supBound
  | .twist => D.cert.twist
  | .periodMax => D.cert.periodMax
  | .defectMax => D.cert.defectMax
  | .stiffNorm => D.cert.stiffNorm
  | .stiffOffset => D.cert.stiffOffset
  | .stiffRadius => D.cert.stiffRadius
  | .epsSup => N.epsSup
  | .epsGradSup => N.epsGradSup
  | .ratio => N.ratio
  | .coercivity => D.coercivity
  | .pinWeight => D.pinWeight
  | .cMu => (D.pieces 0).cμ
  | .centreSup => B.shift.centreSup
  | .centreGrad => B.shift.centreGrad
  | .boxSup => B.shift.boxSup
  | .boxGrad => B.shift.boxGrad
  | .rowWeightMax => X.rowWeightMax

def ScalarField.value (s : Inputs) : ScalarField → ℝ :=
  ScalarField.valueOf s.D s.X s.N s.B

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
