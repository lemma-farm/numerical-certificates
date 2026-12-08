import Certificate.ShapeCandidate

namespace AlpogeBuckmaster.Translation.CellConstants

open NumericalCertificates
open RowActuators (Layout)
open ShapeCandidate (Data Tests)

def weightChecks : List (TensorMap [ScalarWitness, R0] [R0]) :=
  [fixedField .weight 39 50 true, fixedField .weight 39 50 false]

abbrev weightCertificate := scalarChecksCertificate weightChecks

def sliceScalarArgs (t : ShiftEnclosure.Layout) :
    TensorMap [ShiftEnclosure.Data t, R0] [ScalarWitness, R0] :=
  tensorMap [w,ε] =>
    letTensor scalars : ScalarWitness := ShiftEnclosure.slice w 0;
    yieldTensors [scalars,ε]

/-- Select the existing scalar prefix of the same shift table used by the shape decoder. -/
def weightArgs (s : Layout n) : TensorMap (Data s :: Tests s) [ScalarWitness, R0] :=
  let keep : TensorMap (Data s :: Tests s) [Data s] :=
    tensorMap [w,_ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [w]
  let slack : TensorMap (Data s :: Tests s) [R0] :=
    tensorMap [_w,ε,_r,_z,_v,_q,_σ,_y,_h] => yieldTensors [ε]
  ((keep.pipeMaps (ShapeCandidate.shiftInput s)).pairMaps slack).pipeMaps (sliceScalarArgs s.rowShift.shift)

/-- Check the fixed weight on the existing candidate without extending its data or tests. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := (ShapeCandidate.certificate s).premise
  conclusion :=
    let weight := weightCertificate.conclusion
    Region.inter (ShapeCandidate.certificate s).conclusion
      ⟨weight.shapes, (weightArgs s).pipeMaps weight.residuals⟩

end AlpogeBuckmaster.Translation.CellConstants
