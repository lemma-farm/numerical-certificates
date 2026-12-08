import NumericalCertificates.DSL
import NumericalCertificates.Real

namespace AlpogeBuckmaster.Translation
open NumericalCertificates

abbrev R0 : TensorTy := ⟨.real, []⟩

/-- The two strict upper bounds in the transfer and first smallness clauses.
Input order is transfer loss, total coercivity constant, weight, sup bound. -/
def strictBounds : TensorMap [R0, R0, R0, R0] [R0, R0] :=
  tensorMap [loss, total, weight, sup] =>
    letTensor transfer : R0 := ∑ᵀ over [loss] => 1 - loss;
    letTensor small : R0 := ∑ᵀ over [total, weight, sup] =>
      1 - 2 * total * (1 / Expr.sqrt (2 * Expr.pi * (2 * Expr.sqrt weight))) * sup;
    yieldTensors [transfer, small]

end AlpogeBuckmaster.Translation
