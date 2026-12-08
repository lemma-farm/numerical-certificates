import Certificate.ModeBounds

namespace AlpogeBuckmaster.Translation.ModeCover

open NumericalCertificates

/-- The inputs are the charged point coefficients, the azimuth and coordinates,
and the three exterior envelope values. -/
def exteriorPoint : TensorMap
    [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0] :=
  tensorMap [hess,curlGrad,curl,grad,vel,cross,k,r,z,gradLow,velHigh,crossHigh,ε] =>
    letTensor gain1 : R0 := ∑ᵀ over [k,r] => ((k-1+|k-1|)/2)^2/r^2;
    letTensor gain2 : R0 := ∑ᵀ over [k,r] => ((k-2+|k-2|)/2)^2/r^2;
    letTensor c : R0 := ∑ᵀ over [curl,curlGrad,gain1] => curl+curlGrad*gain1;
    letTensor h : R0 := ∑ᵀ over [hess,ε] => ε+hess;
    letTensor g : R0 := ∑ᵀ over [grad,c,hess,gain2,gradLow,ε] =>
      ε+grad+(c-|c|)+hess*gain2-gradLow;
    letTensor v : R0 := ∑ᵀ over [r,z,vel,velHigh,ε] =>
      ε+velHigh-(Expr.sqrt (r^2+z^2))^2*((-vel+|vel|)/2);
    letTensor x : R0 := ∑ᵀ over [r,z,cross,crossHigh,ε] =>
      ε+crossHigh-Expr.sqrt (r^2+z^2)*cross;
    yieldTensors [h,g,v,x]

abbrev StretchArgs := [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0]

def pointStretchPart : TensorMap (StretchArgs ++ [R0,R0,R0,R0]) StretchArgs :=
  tensorMap [h,cg,c,g,v,x,st,s,m,w,l,cc,gc,vc,_k,_r,_shift,_ε] =>
    yieldTensors [h,cg,c,g,v,x,st,s,m,w,l,cc,gc,vc]

def pointTestPart : TensorMap (StretchArgs ++ [R0,R0,R0,R0]) [R0,R0,R0,R0] :=
  tensorMap [_h,_cg,_c,_g,_v,_x,_st,_s,_m,_w,_l,_cc,_gc,_vc,k,r,shift,ε] =>
    yieldTensors [k,r,shift,ε]

/-- Compute the stretch correction before evaluating the five point inequalities. -/
def chargedPointTest : TensorMap (StretchArgs ++ [R0,R0,R0,R0]) [R0,R0,R0,R0,R0] :=
  TensorMap.pipeMaps (TensorMap.pairMaps
    (TensorMap.pipeMaps pointStretchPart ModeBounds.withStretch) pointTestPart) ModeBounds.pointTest

def exteriorStretchPart : TensorMap (StretchArgs ++ [R0,R0,R0,R0,R0,R0,R0]) StretchArgs :=
  tensorMap [h,cg,c,g,v,x,st,s,m,w,l,cc,gc,vc,_k,_r,_z,_grad,_vel,_cross,_ε] =>
    yieldTensors [h,cg,c,g,v,x,st,s,m,w,l,cc,gc,vc]

def exteriorTestPart : TensorMap (StretchArgs ++ [R0,R0,R0,R0,R0,R0,R0]) [R0,R0,R0,R0,R0,R0,R0] :=
  tensorMap [_h,_cg,_c,_g,_v,_x,_st,_s,_m,_w,_l,_cc,_gc,_vc,k,r,z,grad,vel,cross,ε] =>
    yieldTensors [k,r,z,grad,vel,cross,ε]

/-- Use the same stretch correction for the spatial exterior comparisons. -/
def chargedExteriorPoint : TensorMap (StretchArgs ++ [R0,R0,R0,R0,R0,R0,R0]) [R0,R0,R0,R0] :=
  TensorMap.pipeMaps (TensorMap.pairMaps
    (TensorMap.pipeMaps exteriorStretchPart ModeBounds.withStretch) exteriorTestPart) exteriorPoint

/-- With the shape-specific upper bound for the inverse-square constant as
the fourth input, check the exterior scalar budget and signs. -/
def exteriorBudget : TensorMap [R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [invSq,gradLow,velHigh,upper,crossHigh,ε] =>
    letTensor v : R0 := ∑ᵀ over [velHigh,ε] => ε+velHigh;
    letTensor x : R0 := ∑ᵀ over [crossHigh,ε] => ε+crossHigh;
    letTensor bound : R0 := ∑ᵀ over [upper,invSq,ε] => ε+upper-invSq;
    letTensor margin : R0 := ∑ᵀ over [gradLow,invSq,velHigh,crossHigh,ε] =>
      ε+gradLow-(velHigh/invSq+crossHigh/Expr.sqrt invSq);
    yieldTensors [v,x,bound,margin,invSq]

/-- Compare the paper's three mode charges and length with the entry charges. -/
def chargeCoverage : TensorMap
    [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0] :=
  tensorMap [stretch,strain,mean,wave,len,modeCurl,modeMean,modeWave,modeLen,ε] =>
    letTensor st : R0 := ∑ᵀ over [stretch,ε] => ε+stretch;
    letTensor c : R0 := ∑ᵀ over [strain,modeCurl,ε] => ε+strain-modeCurl;
    letTensor m : R0 := ∑ᵀ over [mean,modeMean,ε] => ε+mean-modeMean;
    letTensor w : R0 := ∑ᵀ over [wave,modeWave,ε] => ε+wave-modeWave;
    letTensor l : R0 := ∑ᵀ over [len,modeLen,ε] => ε-|modeLen-len|;
    yieldTensors [st,c,m,w,l,len]

/-- Compare the actual cell-calculus entry charges with the off-mode entries. -/
def chargeDominance : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0] :=
  tensorMap [curl,grad,vel,stretch,otherCurl,otherGrad,otherVel,otherStretch,ε] =>
    letTensor c : R0 := ∑ᵀ over [curl,otherCurl,ε] => ε+otherCurl-curl;
    letTensor g : R0 := ∑ᵀ over [grad,otherGrad,ε] => ε+otherGrad-grad;
    letTensor v : R0 := ∑ᵀ over [vel,otherVel,ε] => ε+otherVel-vel;
    letTensor s : R0 := ∑ᵀ over [stretch,otherStretch,ε] => ε-|stretch-otherStretch|;
    yieldTensors [c,g,v,s]

/-- Uniform boundedness on the exterior uses the same charge and length as
the coverage check. The two products are signed in the paper predicate. -/
def chargeBounds : TensorMap [R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [cap,curl,mean,gradient,len,ε] =>
    letTensor c : R0 := ∑ᵀ over [cap,curl,ε] => ε+cap-|curl|;
    letTensor m : R0 := ∑ᵀ over [cap,mean,ε] => ε+cap-|mean|;
    letTensor g : R0 := ∑ᵀ over [cap,gradient,ε] => ε+cap-|gradient|;
    letTensor w : R0 := ∑ᵀ over [cap,gradient,len,ε] => ε+cap-gradient*len;
    letTensor i : R0 := ∑ᵀ over [cap,gradient,len,ε] => ε+cap-gradient/len;
    yieldTensors [c,m,g,w,i]

def chargeSignsAndBounds : TensorMap [R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0,R0] :=
  tensorMap [cap,curl,grad,vel,stretch,ε] =>
    letTensor c : R0 := ∑ᵀ over [curl,ε] => ε+curl;
    letTensor g : R0 := ∑ᵀ over [grad,ε] => ε+grad;
    letTensor v : R0 := ∑ᵀ over [vel,ε] => ε+vel;
    letTensor cb : R0 := ∑ᵀ over [cap,curl,ε] => ε+cap-|curl|;
    letTensor gb : R0 := ∑ᵀ over [cap,grad,ε] => ε+cap-|grad|;
    letTensor vb : R0 := ∑ᵀ over [cap,vel,ε] => ε+cap-|vel|;
    letTensor sb : R0 := ∑ᵀ over [cap,stretch,ε] => ε+cap-|stretch|;
    yieldTensors [c,g,v,cb,gb,vb,sb]

def nonneg : TensorMap [R0,R0] [R0] :=
  tensorMap [x,ε] =>
    letTensor margin : R0 := ∑ᵀ over [x,ε] => ε+x;
    yieldTensors [margin]

/-- A kernel reads only values extracted from the same packed candidate and
query. The premise specifies the continuous test domain. -/
def checked {shapes : List Shape} (domain : Region P Q)
    (values : TensorMap (P :: Q) input)
    (kernel : TensorMap input (shapes.map fun s => ⟨.real,s⟩)) : Certificate P Q where
  premise := domain
  conclusion := ⟨shapes,TensorMap.pipeMaps values kernel⟩

/-- A replay plan for a finite tensor program on the same candidate as the
other programs. The query domain and its encoding are linked in Lean. -/
structure Replay (w : Tensor P) {input : List TensorTy} {shapes : List Shape}
    (kernel : TensorMap input (shapes.map fun s => ⟨.real,s⟩))
    (args : A → Tuple Tensor input) where
  queries : List TensorTy
  domain : Region P queries
  values : TensorMap (P :: queries) input
  encode : A → Tuple Tensor queries
  admits : ∀ a, domain.Mem w (encode a)
  eval_eq : ∀ a, values.eval (.cons w (encode a)) = args a
  checks : ∀ q, domain.Mem w q → (checked domain values kernel).conclusion.Mem w q

end AlpogeBuckmaster.Translation.ModeCover
