import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode
open ComplexNode (CMat CVec)

private def quadratic (A : Slot Γ (CMat n n)) (x : Slot Γ (CVec n)) : Step Γ R0 :=
  ∑ᵀ over [x[i] as u, A[i,j] as a, x[j] as v] => (Expr.pair u.re (-u.im) * a * v).re

/-- Compare the claimed credit with the inverse test form applied to the trace data. -/
def creditMargin (tests data : Nat) :
    TensorMap [Mat tests tests, Mat tests data, CMat data data, CVec data, R0] [R0] :=
  tensorMap [inverse, traceMap, credit, g, ε] =>
    letTensor trace : CVec tests :=
      ∑ᵀ (i) over [traceMap[i,d] as a, g[d] as u] => Expr.toComplex a * u;
    letTensor inverseComplex : CMat tests tests :=
      ∑ᵀ (i,j) over [inverse[i,j] as a] => Expr.toComplex a;
    letTensor available : R0 := quadratic inverseComplex trace;
    letTensor claimed : R0 := quadratic credit g;
    letTensor margin : R0 := ∑ᵀ over [available, claimed, ε] => available - claimed + ε;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.CreditPatch
