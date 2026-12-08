import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode

/-- Test that the real matrix dominates the scalar physical energy bound. -/
def energyResidual (tests : Nat) (harmonic : ℤ) :
    TensorMap [Mat tests tests, Vec tests, R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [testForm, x, inner, outer, height, lower, slope, ε] =>
    letTensor cap : R0 := ∑ᵀ over [inner, outer, height, lower, slope] =>
      (outer-inner) * height * (outer / lower * (Expr.toReal (.integer tests) * slope^2 *
        (2 + Expr.toReal (.integer harmonic)^2 * height^2 / inner^2)));
    letTensor weight : R0 := ∑ᵀ over [x[i] as u] => u^2;
    letTensor form : R0 := ∑ᵀ over [x[i] as u, testForm[i,j] as a, x[j] as v] => u * a * v;
    letTensor margin : R0 := ∑ᵀ over [cap, weight, form, ε] => form - cap * weight + ε;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.CreditPatch
