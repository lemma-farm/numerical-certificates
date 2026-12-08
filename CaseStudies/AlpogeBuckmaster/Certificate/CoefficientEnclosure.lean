import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.CoefficientEnclosure
open NumericalCertificates RealNode

private def positive (x : Expr V .real) : Expr V .real :=
  let z := x + |x|
  z/z

abbrev EpsArgs := List.replicate 24 R0
abbrev MuArgs := List.replicate 15 R0

/-- Each epsilon piece contributes to the shared coefficient and to the
gain and losses. Frequencies and harmonic sums are the corresponding
point values, or the bounds of a set of labels. -/
def epsProgram : TensorMap EpsArgs [R0,R0,R0,R0,R0] :=
  tensorMap [mem,w,dw,s₁,s₂,len,t₀,t₁,t₂,t₃,scale,speed,frame,freq,
      in₀,in₁,in₂,in₃,out₀,out₁,out₂,out₃,sV,sGV] =>
    letTensor share : R0 := ∑ᵀ over [mem,w,dw,s₁,s₂,out₀,scale] =>
      s₁*mem*positive (w+dw) + s₂*positive w*out₀/scale;
    letTensor speedLoss : R0 := ∑ᵀ over [w,speed,dw,s₁] => (w*speed+dw)^2/(4*s₁);
    letTensor scaleLoss : R0 := ∑ᵀ over [w,scale,in₀,s₂] => w^2*scale*in₀/(4*s₂);
    letTensor localLoss : R0 := ∑ᵀ over [frame,t₀,sV,len,sGV] =>
      |frame| + (1/2)*(1+t₀)*sV + (1/2)*len*sGV;
    letTensor harmonicLoss : R0 := ∑ᵀ over [t₁,in₁,t₂,in₃,t₃,in₂] =>
      (1/2)*t₁*in₁ + (1/2)*t₂*in₃ + (1/2)*t₃*in₂;
    letTensor gain : R0 := ∑ᵀ over [mem,w,freq,speedLoss,scaleLoss,localLoss,harmonicLoss] =>
      mem * (w*freq - speedLoss - scaleLoss - w*(localLoss + harmonicLoss));
    letTensor curlLoss : R0 := ∑ᵀ over [w,out₁,t₁] => w*out₁/(2*t₁);
    letTensor strainLoss : R0 := ∑ᵀ over [w,mem,sV,t₀,out₂,t₃] =>
      w*(mem*sV/(2*t₀)+out₂/(2*t₃));
    letTensor velocityLoss : R0 := ∑ᵀ over [w,mem,sGV,len,out₃,t₂] =>
      w*(mem*sGV/(2*len)+out₃/(2*t₂));
    yieldTensors [share,gain,curlLoss,strainLoss,velocityLoss]

/-- The second inward amplitude enters the exact gain. Supplying zero
for this amplitude gives the paper's conservative setwise formula. -/
def muProgram : TensorMap MuArgs [R0,R0,R0] :=
  tensorMap [mem,w,dw,share,t₄,eta,speed,frame,freq,in₀,in₁,out₀,out₁,cμ,hsum] =>
    letTensor strainLoss : R0 := ∑ᵀ over [mem,w,dw,share,out₀,t₄] =>
      mem*positive (w+dw)*share + w*out₀/(2*t₄);
    letTensor gain : R0 := ∑ᵀ over [mem,w,dw,share,t₄,eta,speed,frame,freq,in₀,in₁,cμ,hsum] =>
      mem*((1-cμ)*w*freq - (w*speed+dw)^2/(4*share)
        - w*|frame| - (1/2)*t₄*w*in₀ - (1/2)*eta*w^2 - hsum*(hsum-in₁)/(2*eta));
    letTensor loss : R0 := ∑ᵀ over [hsum,out₁,eta] => hsum*out₁/(2*eta);
    yieldTensors [strainLoss,gain,loss]

end AlpogeBuckmaster.Translation.CoefficientEnclosure
