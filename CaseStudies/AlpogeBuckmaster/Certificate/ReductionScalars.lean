import Certificate.CertificateScalarsAssembly
import Certificate.ReductionAdjoint

namespace AlpogeBuckmaster.Translation.ReductionScalars

open NumericalCertificates

abbrev shape (s : ReductionAdjoint.Layout n) : RowActuators.Layout n := s.base.base.base.base
abbrev width (s : ReductionAdjoint.Layout n) := ReductionAdjoint.width s +
  AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s)
abbrev Data (s : ReductionAdjoint.Layout n) := CertificateScalarsAssembly.Data (shape s) (width s)
abbrev Tests (s : ReductionAdjoint.Layout n) := ReductionAdjoint.Tests s

def shapeInput (s : ReductionAdjoint.Layout n) :
    TensorMap [ReductionAdjoint.Data s] [ShapeCandidate.Data (shape s)] :=
  (AppendBlock.prefixMap (ReductionAdjoint.width s) (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s))).pipeMaps
    ((ReductionAdjoint.adjointInput s.base).pipeMaps (AdjointCandidate.baseInput s.base.base.base))

def certificate (s : ReductionAdjoint.Layout n) : Certificate (Data s) (Tests s) :=
  CertificateScalarsAssembly.certificate (shape s) (shapeInput s) (ReductionAdjoint.certificate s)

end AlpogeBuckmaster.Translation.ReductionScalars
