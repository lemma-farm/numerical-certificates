import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode

/-- The selected power and the separate L² check share the pointwise envelope. -/
def radialChecks (m p : ℕ) :
    TensorMap [Vec (m+2),Vec (m+2),R0,R0,Vec 3,Vec 3,R0] [Vec (m+2),R0,R0,R0,R0] :=
  tensorMap [knots,heights,size,l2,y,value,ε] =>
    letTensor positive : Vec (m+2) := ∑ᵀ (i) over [heights[i] as h,ε] => h+ε;
    letTensor mass : R0 := ShiftEnclosure.mass m p knots heights;
    letTensor budget : R0 := ∑ᵀ over [size,mass,ε] => size^p-mass+ε;
    letTensor ySq : R0 := ShiftEnclosure.normSq y;
    letTensor radius : R0 := ∑ᵀ over [ySq] => Expr.sqrt ySq;
    letTensor envelope : R0 := ShiftEnclosure.envelope m heights knots radius;
    letTensor valueSq : R0 := ShiftEnclosure.normSq value;
    letTensor pointwise : R0 := ∑ᵀ over [envelope,valueSq,ε] => envelope-Expr.sqrt valueSq+ε;
    letTensor l2Sign : R0 := ∑ᵀ over [l2,ε] => l2+ε;
    letTensor l2Mass : R0 := ShiftEnclosure.mass m 2 knots heights;
    letTensor l2Budget : R0 := ∑ᵀ over [l2,l2Mass,ε] => l2^2-l2Mass+ε;
    yieldTensors [positive,budget,pointwise,l2Sign,l2Budget]

end AlpogeBuckmaster.Translation.AdjointEnclosure
