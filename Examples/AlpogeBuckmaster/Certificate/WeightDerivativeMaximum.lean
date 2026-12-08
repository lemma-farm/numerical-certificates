import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates

private def maxRows : TensorMap [R0,R0] [R0] :=
  tensorMap [a,b] =>
    letTensor peak : R0 := ∑ᵀ over [a,b] => (a+b+|a-b|)/2;
    yieldTensors [peak]

/-- Take the maximum of finitely many scalar outputs and zero. -/
def maxScalarMaps : List (TensorMap Γ [R0]) → TensorMap Γ [R0]
  | [] => .bind (t := R0) (∑ᵀ over [] => 0) (.ret (.cons .here .nil))
  | f :: fs => (f.pairMaps (maxScalarMaps fs)).pipeMaps maxRows

end AlpogeBuckmaster.Translation.WeightEnclosure
