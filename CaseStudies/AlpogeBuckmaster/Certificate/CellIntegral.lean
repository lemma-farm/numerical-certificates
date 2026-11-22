import Certificate.Scalars

namespace AlpogeBuckmaster.Translation.CellIntegral
open NumericalCertificates

/-- Monomial coefficients on one normalized cell axis, in increasing order. -/
abbrev Coeff (n : Nat) : TensorTy := ⟨.real, [n]⟩

def value (n : Nat) : TensorMap [Coeff n, R0] [R0] :=
  tensorMap [coef, point] =>
    letTensor v : R0 := ∑ᵀ () over [coef[i] as c, point[] as x] => c * x ^ NatExpr.ofInt i;
    yieldTensors [v]

def moment (n : Nat) : TensorMap [Coeff n] [R0] :=
  tensorMap [coef] =>
    letTensor m : R0 := ∑ᵀ () over [coef[i] as c] => c / Expr.toReal (i + 1);
    yieldTensors [m]

/-- Exact pairing of two real polynomial factors on the normalized axis.
The contraction performs the monomial convolution without a product table. -/
def pairing (m n : Nat) : TensorMap [Coeff m, Coeff n] [R0] :=
  tensorMap [left, right] =>
    letTensor z : R0 := ∑ᵀ () over [left[i] as a, right[j] as b] =>
      a * b / Expr.toReal (i+j+1);
    yieldTensors [z]

end AlpogeBuckmaster.Translation.CellIntegral
