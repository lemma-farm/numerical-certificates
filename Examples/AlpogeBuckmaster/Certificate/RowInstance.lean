import Certificate.RowShift

namespace AlpogeBuckmaster.Translation.RowInstance
open NumericalCertificates

def rowBoundGe : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [p, ε] =>
    letTensor coercivity : R0 := readField p .coercivity;
    letTensor rowBound : R0 := readField p .rowBound;
    letTensor cap : R0 := readField p .rowWeightMax;
    letTensor margin : R0 := ∑ᵀ over [coercivity, rowBound, cap, ε] =>
      coercivity * rowBound^2 - cap + ε;
    yieldTensors [margin]

def rowBoundCheck (s : RowShift.Layout n) : Region (RowShift.Data s) (RowShift.Tests s) :=
  let check := ShiftEnclosure.block s.shift 0 (scalarChecksCertificate [rowBoundGe])
  ⟨check.shapes, (RowShift.shiftArgs s).pipeMaps check.residuals⟩

/-- Check the row bound against the same scalar block that supplies the row cap
and coercivity to the original row and shift checks. -/
def certificate (s : RowShift.Layout n) : Certificate (RowShift.Data s) (RowShift.Tests s) where
  premise := (RowShift.certificate s).premise
  conclusion := Region.inter (RowShift.certificate s).conclusion (rowBoundCheck s)

end AlpogeBuckmaster.Translation.RowInstance
