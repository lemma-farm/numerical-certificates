import Certificate.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode ComplexNode

/-- Repack the shared complex prefix and the separate real coefficient block. -/
def pack (a b : ℕ) : TensorMap [CVec a, Vec b] [AppendBlock.Data a b] :=
  tensorMap [v,h] =>
    letTensor front : CVec (a+b) := ∑ᵀ (i) over [v[j] as z] => δ[j,i]*z;
    letTensor tail : CVec (a+b) := ∑ᵀ (i) over [h[j] as x] => δ[.integer a+j,i]*Expr.toComplex x;
    letTensor out : CVec (a+b) := ∑ᵀ (i) over [front[i] as z,tail[i] as x] => z+x;
    yieldTensors [out]

end AlpogeBuckmaster.Translation.AdjointEnclosure
