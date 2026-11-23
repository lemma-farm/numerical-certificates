import Certificate.WeightDerivativeShare
import Certificate.WeightDerivativeBoundMap

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode

/-- Packed convection-share upper bound on the original weight and harmonic tables. -/
def packedShareHatMap (s : Layout width c e m) (b : BoundLayout width e m) :
    TensorMap (ShareQuery width) [R0] :=
  packedShareMap s b fun i => packedGradientBoundMap s.length (s.eps i).weight 1

end AlpogeBuckmaster.Translation.WeightEnclosure
