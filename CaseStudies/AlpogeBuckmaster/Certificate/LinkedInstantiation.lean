import Certificate.AdjointLinks
import Certificate.InstantiationCandidate

namespace AlpogeBuckmaster.Translation.LinkedInstantiation
open NumericalCertificates
open InstantiationCandidate (Layout)

abbrev parameters (s : Layout n) := AdjointLinks.parameters s.base
abbrev prefixWidth (s : Layout n) := (InstantiationCandidate.Data s).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (prefixWidth s) (AdjointLinks.coefficientWidth (parameters s))
abbrev Tests (s : Layout n) := InstantiationCandidate.Tests s

/-- Append the exact-link coefficients once to the pressure and adjoint candidate. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  AppendBlock.certificate (InstantiationCandidate.certificate s) (AdjointLinks.coefficientBlock (parameters s))

end AlpogeBuckmaster.Translation.LinkedInstantiation
