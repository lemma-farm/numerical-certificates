import Certificate.InstanceDataReduction
import Certificate.ReductionScalars

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates
open InstanceData.Reduction (Layout)

abbrev baseWidth (s : Layout n width c e m) := (InstanceData.Reduction.Data s).shape.head!
abbrev shape (s : Layout n width c e m) := ReductionScalars.shape s.base
abbrev Data (s : Layout n width c e m) := CertificateScalarsAssembly.Data (shape s) (baseWidth s)

def shapeInput (s : Layout n width c e m) :
    TensorMap [InstanceData.Reduction.Data s] [ShapeCandidate.Data (shape s)] :=
  (InstanceData.ReductionView.reductionInput s.base s.model width).pipeMaps (ReductionScalars.shapeInput s.base)

/-- Extend the full instance prefix with the scalar, actuator-energy and
nontriviality tests. Both branches read the pre-existing shape prefix. -/
def certificate (s : Layout n width c e m) : Certificate (Data s) (InstanceData.Reduction.Tests s) :=
  CertificateScalarsAssembly.certificate (shape s) (shapeInput s) (InstanceData.Reduction.certificate s)

end AlpogeBuckmaster.Translation.InstanceScalars
