import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode

/-- Both margins are positive exactly at `-1` and the zero-based indices below `width`. -/
def optionalIndices (n width : Nat) : TensorMap [Flags n] [Vec n, Vec n] :=
  tensorMap [index] =>
    letTensor lower : Vec n := ∑ᵀ (j) over [index[j] as i] => Expr.toReal (i + 2);
    letTensor upper : Vec n := ∑ᵀ (j) over [index[j] as i] => Expr.toReal (.integer width - i);
    yieldTensors [lower, upper]

end AlpogeBuckmaster.Translation.ComplexNode
