import Certificate.AdjointCandidate
import Certificate.AppendBlock
import Certificate.PressureShape

namespace AlpogeBuckmaster.Translation.InstantiationCandidate
open NumericalCertificates

structure Layout (n : ℕ) where
  base : AdjointCandidate.Layout n
  pressure : PressureShape.Layout base.base.rowShift.shift.chart.parameters

abbrev width (s : Layout n) := (AdjointCandidate.Data s.base).shape.head!
abbrev pressureWidth (s : Layout n) := (PressureShape.Data s.pressure).shape.head!
abbrev Data (s : Layout n) := AppendBlock.Data (width s) (pressureWidth s)
abbrev Tests (s : Layout n) := AdjointCandidate.Tests s.base

/-- The velocity, pressure and adjoint fields are projections of a single
complex vector; the pressure block uses its real suffix. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  AppendBlock.certificate (AdjointCandidate.certificate s.base) (PressureShape.certificate s.pressure)

end AlpogeBuckmaster.Translation.InstantiationCandidate
