import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode

/-- Check every component of a finite integer comparison. -/
def metadataEqual (n : ℕ) : TensorMap [Flags n] [Vec n] :=
  tensorMap [gap] =>
    letTensor residual : Vec n := ∑ᵀ (i) over [gap[i] as d] => Expr.toReal (δ[d]);
    yieldTensors [residual]

/-- Count the components that differ in a finite integer comparison. -/
def metadataMismatch (n : ℕ) : TensorMap [Flags n] [R0] :=
  tensorMap [gap] =>
    letTensor residual : R0 := ∑ᵀ over [gap[i] as d] => 1 - Expr.toReal (δ[d]);
    yieldTensors [residual]

end AlpogeBuckmaster.Translation.TreeRowReason
