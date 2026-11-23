import Certificate.ReferenceInstantiation
import Certificate.AdjointLinks

namespace AlpogeBuckmaster.Translation.ReductionCandidate
open NumericalCertificates
open InstantiationCandidate (Layout)

abbrev parameters (s : Layout n) := AdjointLinks.parameters s.base
abbrev width (s : Layout n) := (ReferenceInstantiation.Data s).shape.head!
abbrev linksWidth (s : Layout n) := AdjointLinks.coefficientWidth (parameters s)
abbrev Data (s : Layout n) := AppendBlock.Data (width s) (linksWidth s)

/-- The shared reference, pressure, shift and adjoint coefficients are followed
by the affine multiplier and pin coefficients used in the exact links. -/
def certificate (s : Layout n) : Certificate (Data s) (ReferenceInstantiation.Tests s) :=
  AppendBlock.certificate (ReferenceInstantiation.certificate s) (AdjointLinks.coefficientBlock (parameters s))

end AlpogeBuckmaster.Translation.ReductionCandidate
