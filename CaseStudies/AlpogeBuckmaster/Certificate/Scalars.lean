import NumericalCertificates.DSL
import NumericalCertificates.Real

namespace AlpogeBuckmaster.Translation
open NumericalCertificates

abbrev R0 : TensorTy := ⟨.real, []⟩

/-- The two strict upper bounds in the transfer and first smallness clauses.
Input order is transfer loss, total coercivity constant, weight, sup bound. -/
def strictBounds : TensorMap [R0, R0, R0, R0] [R0, R0] :=
  tensorMap [loss, total, weight, sup] =>
    letTensor transfer : R0 := ∑ᵀ () over [loss[] as t] => 1 - t;
    letTensor small : R0 := ∑ᵀ () over [total[] as c, weight[] as w, sup[] as m] =>
      1 - 2 * c * (1 / Expr.sqrt (2 * Expr.pi * (2 * Expr.sqrt w))) * m;
    yieldTensors [transfer, small]

end AlpogeBuckmaster.Translation
