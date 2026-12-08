import Certificate.AdjointCandidate
import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointLinks
open NumericalCertificates RealNode
open AdjointCandidate (Layout)

/-- The affine multiplier's constant row and tangent matrix, followed by
the pin coefficients, with adjoints indexing rows and pins indexing columns. -/
abbrev coefficientWidth (k : ℕ) := k + k*k + k*k
abbrev Coefficients (k : ℕ) := Vec (coefficientWidth k)
abbrev parameters (s : Layout n) := s.base.rowShift.shift.chart.parameters
abbrev prefixWidth (s : Layout n) := (AdjointCandidate.Data s).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (prefixWidth s) (coefficientWidth (parameters s))
abbrev Tests (s : Layout n) := AdjointCandidate.Tests s

/-- These coefficients are free in the exact link equations. Both uses of
each shared coefficient are installed by the decoder. -/
def coefficientBlock (k : ℕ) : Certificate (Coefficients k) [R0] where
  premise := ⟨[[]],tensorMap [_w,ε] => yieldTensors [ε]⟩
  conclusion := ⟨[],tensorMap [_w,_ε] => yieldTensors []⟩

def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  AppendBlock.certificate (AdjointCandidate.certificate s) (coefficientBlock (parameters s))

end AlpogeBuckmaster.Translation.AdjointLinks
