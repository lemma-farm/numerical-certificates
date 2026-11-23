import Certificate.ShapeCandidate

namespace AlpogeBuckmaster.Translation.CertificateScalars
open NumericalCertificates

private def periodInputs (t : ShiftEnclosure.Layout) :
    TensorMap (ShapeValues.Data t :: ShapeValues.Tests t) [R0, R0, R0] :=
  let freq := (ShapeValues.projectedArgs t).pipeMaps (ShapeValues.frequency t)
  let bound : TensorMap (ShiftEnclosure.Data t :: ShiftEnclosure.Tests t) [R0, R0] :=
    tensorMap [w,ε,_q,_σ,_y,_h] =>
      letTensor upper : R0 := ShiftEnclosure.readAt w ScalarField.periodMax.column;
      yieldTensors [upper,ε]
  freq.pairMaps ((ShapeValues.shiftArgs t).pipeMaps bound)

private def periodResidual :
    TensorMap [R0, R0, R0] [R0] :=
  tensorMap [freq,upper,ε] =>
    letTensor margin : R0 := ∑ᵀ over [freq,upper,ε] => upper - 1 / freq + ε;
    yieldTensors [margin]

/-- Check the period ceiling at every projected parameter using the period cap
from the existing shift table. -/
def periodCheck (s : RowActuators.Layout n) :
    Region (ShapeCandidate.Data s) (ShapeCandidate.Tests s) :=
  ⟨[[]], (ShapeCandidate.shapeArgs s).pipeMaps
    ((periodInputs s.rowShift.shift).pipeMaps periodResidual)⟩

end AlpogeBuckmaster.Translation.CertificateScalars
