import Certificate.CellConstants
import Certificate.CertificateScalarsPeriod

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates
open RowActuators (Layout)
open ShapeCandidate (Data Tests)

def twistResidual : TensorMap [ScalarWitness, R0] [R0] :=
  tensorMap [w, ε] =>
    letTensor twist : R0 := readField w .twist;
    letTensor margin : R0 := ∑ᵀ over [twist, ε] => ε - |(twist - 1) * (twist - 2)|;
    yieldTensors [margin]

abbrev twistCertificate := scalarChecksCertificate [twistResidual]

/-- Test that the existing real twist column is exactly one or two. -/
def twistCheck (s : Layout n) : Region (Data s) (Tests s) :=
  let twist := twistCertificate.conclusion
  ⟨twist.shapes, (CellConstants.weightArgs s).pipeMaps twist.residuals⟩

/-- The scalar tests and the cell candidate share all packed data and test inputs. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := (CellConstants.certificate s).premise
  conclusion := (CellConstants.certificate s).conclusion.inter ((twistCheck s).inter (periodCheck s))

end AlpogeBuckmaster.Translation.CertificateScalars
