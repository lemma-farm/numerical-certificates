import NumericalCertificates.DSL

/-! Exact rational comparisons using integer residuals. The inputs come from
the canonical numerator and positive denominator of Lean's `Rat`. -/

namespace NonUniqueEuler.Verify.RationalDSL

open NumericalCertificates

variable {V : Kind → Type}

/-- Strict comparison: the cross-multiplied difference between the second and first inputs. -/
def ltResidual (x xd y yd : Expr V .int) : Expr V .int := y * xd - x * yd

/-- On integer inputs, adding one expresses weak comparison by strict positivity. -/
def leResidual (x xd y yd : Expr V .int) : Expr V .int := ltResidual x xd y yd + 1

/-- The equality residual is positive exactly when the cross products agree. -/
def eqResidual (x xd y yd : Expr V .int) : Expr V .int := .delta (ltResidual x xd y yd)

end NonUniqueEuler.Verify.RationalDSL
