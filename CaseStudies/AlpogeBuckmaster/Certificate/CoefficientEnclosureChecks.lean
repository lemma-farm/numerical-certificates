import Certificate.Scalars

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure

open NumericalCertificates

/-- Check a common lower floor, weighting the velocity coefficient by `r² + z²`. -/
def floorTest : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [floor,h,cg,c,g,v,r,z,ε] =>
    letTensor hess : R0 := ∑ᵀ over [ε,floor,h] => ε+(floor+h);
    letTensor curlGrad : R0 := ∑ᵀ over [ε,floor,cg] => ε+(floor+cg);
    letTensor curl : R0 := ∑ᵀ over [ε,floor,c] => ε+(floor+c);
    letTensor grad : R0 := ∑ᵀ over [ε,floor,g] => ε+(floor+g);
    letTensor vel : R0 := ∑ᵀ over [ε,floor,v,r,z] => ε+(floor+(r^2+z^2)*v);
    yieldTensors [hess,curlGrad,curl,grad,vel]

/-- Check the five lower bounds against the coefficients of the specified mode. -/
def resolvedTest : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [lh,lcg,lc,lg,lv,h,cg,c,g,v,ε] =>
    letTensor hess : R0 := ∑ᵀ over [ε,h,lh] => ε+(h-lh);
    letTensor curlGrad : R0 := ∑ᵀ over [ε,cg,lcg] => ε+(cg-lcg);
    letTensor curl : R0 := ∑ᵀ over [ε,c,lc] => ε+(c-lc);
    letTensor grad : R0 := ∑ᵀ over [ε,g,lg] => ε+(g-lg);
    letTensor vel : R0 := ∑ᵀ over [ε,v,lv] => ε+(v-lv);
    yieldTensors [hess,curlGrad,curl,grad,vel]

end AlpogeBuckmaster.Translation.CoefficientEnclosure
