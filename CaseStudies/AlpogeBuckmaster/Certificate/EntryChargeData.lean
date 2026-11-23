import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode

/-- Check one corner of the common charge table and its mode's stretch constant. -/
def boundResiduals (resolved : Bool) : TensorMap [R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [cap, value, length, stretch, ε] =>
    letTensor valueBound : R0 := ∑ᵀ over [cap, value, ε] => ε + (cap - |value|);
    letTensor lengthBound : R0 := ∑ᵀ over [cap, length, ε] => ε + (length - 1/cap);
    letTensor stretchBound : R0 := ∑ᵀ over [cap, stretch, ε] => ε + (cap - |stretch|);
    letTensor stretchFloor : R0 := ∑ᵀ over [stretch, ε] =>
      ε + (stretch - if resolved then 0 else Expr.sqrt (7/2));
    yieldTensors [valueBound,lengthBound,stretchBound,stretchFloor,cap]

/-- The balancing length is common to all modes and both gradient charges are nonnegative. -/
def modeResiduals : TensorMap [R0,R0,R0,R0,R0] [R0,R0,R0] :=
  tensorMap [length, defaultLength, product, gradient, ε] =>
    letTensor common : R0 := ∑ᵀ over [length, defaultLength, ε] => ε - |length-defaultLength|;
    letTensor productPos : R0 := ∑ᵀ over [product, ε] => ε + product;
    letTensor gradientPos : R0 := ∑ᵀ over [gradient, ε] => ε + gradient;
    yieldTensors [common,productPos,gradientPos]

end AlpogeBuckmaster.Translation.EntryChargeData
