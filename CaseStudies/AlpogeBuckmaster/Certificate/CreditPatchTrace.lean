import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode

/-- Compare coefficients of the boundary trace on one segment. Multiplication
by the physical radius shifts the bottom-test coefficients by one place. -/
def traceResiduals (tests data degree : Nat) (segment : ℤ) :
    TensorMap [Mat tests data, Flags data, Mat tests degree, Mat data (degree+1), R0]
      [Mat tests (degree+1)] :=
  tensorMap [traceMap, owner, bottom, side, ε] =>
    letTensor shifted : Mat tests (degree+1) :=
      ∑ᵀ (i,e) over [bottom[i,k] as a] => δ[e, k + 1] * a;
    letTensor expansion : Mat tests (degree+1) :=
      ∑ᵀ (i,e) over [traceMap[i,d] as t, owner[d] as s, side[d,e] as a] => δ[s, .integer segment] * t * a;
    letTensor residual : Mat tests (degree+1) :=
      ∑ᵀ (i,e) over [shifted[i,e] as a, expansion[i,e] as b, ε] => ε - |a-b|;
    yieldTensors [residual]

end AlpogeBuckmaster.Translation.CreditPatch
