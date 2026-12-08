import Certificate.PairSurrogate

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates RealNode ComplexNode

abbrev PolynomialCoefficients (n d : ℕ) : TensorTy :=
  ⟨.complex,[n,d+1,d+1]⟩

/-- Evaluate the packed coefficient columns in physical coordinates. -/
def evaluatePolynomials (n d : ℕ) :
    TensorMap [PolynomialCoefficients n d,R0,R0] [CVec n] :=
  tensorMap [coef,r,z] =>
    letTensor value : CVec n := ∑ᵀ (i) over [coef[i,a,b] as c,r,z] =>
      c * Expr.toComplex r ^ NatExpr.ofInt a * Expr.toComplex z ^ NatExpr.ofInt b;
    yieldTensors [value]

private def allowance :
    TensorMap [CVec 1,R0,R0,R0] [R0,R0,R0,R0] :=
  tensorMap [value,h,curvature,ε] =>
    letTensor b : R0 := ∑ᵀ over [value[j] as v] => |v|;
    yieldTensors [b,h,curvature,ε]

/-- Compile both the gradient target and scalar allowance from their
physical-coordinate polynomial tables. -/
def polynomialAllowance (d e : ℕ)
    (source : TensorMap Γ [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0]) :
    TensorMap Γ [CVec 9,R0,R0,R0,R0] :=
  let target : TensorMap [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0]
      [PolynomialCoefficients 9 d,R0,R0] :=
    tensorMap [a,_b,r,z,_h,_curvature,_ε] => yieldTensors [a,r,z]
  let envelope : TensorMap [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0]
      [PolynomialCoefficients 1 e,R0,R0] :=
    tensorMap [_a,b,r,z,_h,_curvature,_ε] => yieldTensors [b,r,z]
  let tail : TensorMap [PolynomialCoefficients 9 d,PolynomialCoefficients 1 e,R0,R0,R0,R0,R0]
      [R0,R0,R0] :=
    tensorMap [_a,_b,_r,_z,h,curvature,ε] => yieldTensors [h,curvature,ε]
  source.pipeMaps ((target.pipeMaps (evaluatePolynomials 9 d)).pairMaps
    (((envelope.pipeMaps (evaluatePolynomials 1 e)).pairMaps tail).pipeMaps allowance))

end AlpogeBuckmaster.Translation.PairSurrogate
