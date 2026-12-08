import Certificate.CellLeafData

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates

/-- The two floor comparisons and the product, gradient, and length signs at
one cell point. The length is strictly positive, even at zero radius. -/
def margins : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [h,c,hess,curlHess,product,gradient,len,ε] =>
    letTensor m : R0 := ∑ᵀ over [h,hess,ε] => ε+hess-h;
    letTensor n : R0 := ∑ᵀ over [c,curlHess,ε] => ε+curlHess-c;
    letTensor p : R0 := ∑ᵀ over [product,ε] => ε+product;
    letTensor g : R0 := ∑ᵀ over [gradient,ε] => ε+gradient;
    yieldTensors [m,n,p,g,len]

end AlpogeBuckmaster.Translation.CellLeaf
