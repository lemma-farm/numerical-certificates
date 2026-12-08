import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode

/-- Compare the coefficient row of a scaled sum with its target. -/
def combinationResiduals (terms width : ℕ) :
    TensorMap [Vec terms, Mat terms width, Vec width, R0] [Vec width] :=
  tensorMap [scale, rows, target, ε] =>
    letTensor total : Vec width := ∑ᵀ (k) over [scale[i] as a, rows[i,k] as b] => a * b;
    letTensor residual : Vec width := ∑ᵀ (k) over [total[k] as b, target[k] as t, ε] => ε - |b-t|;
    yieldTensors [residual]

end AlpogeBuckmaster.Translation.TreeRowReason
