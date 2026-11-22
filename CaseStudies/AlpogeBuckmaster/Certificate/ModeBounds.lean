import Certificate.Scalars

namespace AlpogeBuckmaster.Translation.ModeBounds
open NumericalCertificates

private def posPart (v : Expr V .real) := (v + |v|) / 2
private def negPart (v : Expr V .real) := v - posPart v
private def gain (k r shift : Expr V .real) := (posPart (k-shift)) ^ 2 / r ^ 2

/-- PointCoef.PassesTest, Appendix B.29. All five weak comparisons are evaluated
at the same mode, radius and shift. The caller supplies the coefficients of that
point, after charging where the original condition calls for it. -/
def pointTest : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [hess, curlGrad, curl, grad, vel, cross, k, r, shift, ε] =>
    letTensor gain1 : R0 := ∑ᵀ over [k, r] => gain k r 1;
    letTensor gain2 : R0 := ∑ᵀ over [k, r] => gain k r 2;
    letTensor curlWithGain : R0 :=
      ∑ᵀ over [curl, curlGrad, gain1] => curl + curlGrad*gain1;
    letTensor f1 : R0 :=
      ∑ᵀ over [grad, curlWithGain, hess, gain2, shift] =>
        grad + 2*negPart curlWithGain + hess*gain2 - shift;
    letTensor f0 : R0 := ∑ᵀ over [vel, shift, gain1] => vel + shift*gain1;
    letTensor hessLe : R0 := ∑ᵀ over [hess, ε] => ε+hess;
    letTensor shiftLe : R0 := ∑ᵀ over [shift, ε] => ε+shift;
    letTensor gradLe : R0 := ∑ᵀ over [f1, ε] => ε+f1;
    letTensor velLe : R0 := ∑ᵀ over [f0, ε] => ε+f0;
    letTensor disc : R0 :=
      ∑ᵀ over [f1, f0, cross, ε] => ε + (4*f1*f0 - cross^2);
    yieldTensors [hessLe,shiftLe,gradLe,velLe,disc]

/-- PointCoef.withStretch, including both wave-gradient charges. -/
def withStretch : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0]
    [R0,R0,R0,R0,R0,R0] :=
  tensorMap [hess, curlGrad, curl, grad, vel, cross, stretch, strain, meanGrad,
      waveGrad, len, curlCharge, gradCharge, velCharge] =>
    letTensor c : R0 := ∑ᵀ over [curl, strain, curlCharge] => curl-strain-curlCharge;
    letTensor g : R0 :=
      ∑ᵀ over [grad, stretch, waveGrad, len, gradCharge] =>
        grad - stretch/2*waveGrad*len - gradCharge;
    letTensor v : R0 :=
      ∑ᵀ over [vel, stretch, waveGrad, len, velCharge] =>
        vel - stretch/2*waveGrad/len - velCharge;
    letTensor z : R0 :=
      ∑ᵀ over [cross, stretch, meanGrad] => cross+stretch*meanGrad;
    yieldTensors [hess,curlGrad,c,g,v,z]


private def leastEigen (axis : Bool) (j lo hi bottom top : Expr V .real) : Expr V .real :=
  let radial := j * (j + (if axis then 2 else 1)) * (2 / (hi-lo))^2
  let height := j * (j+1) * (2 / (top-bottom))^2
  height + negPart (radial - height)

/-- The three tail gains for a cell of fixed type and truncation degree Q.
The last output checks the axis tag against the actual lower radial endpoint.
The enclosing mesh must also impose increasing endpoints. -/
def tailGains (axis : Bool) (Q : Nat) : TensorMap [R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0] :=
  tensorMap [rLo, rHi, zLo, zHi, mode, ε] =>
    letTensor velGain : R0 :=
      ∑ᵀ over [rLo, rHi, zLo, zHi] =>
        leastEigen axis (Expr.toReal (.integer Q)) rLo rHi zLo zHi;
    letTensor baseGain : R0 :=
      ∑ᵀ over [rLo, rHi, zLo, zHi] =>
        (if axis then 1 else rLo) * leastEigen axis (Expr.toReal (.integer (Int.ofNat (Q+1)))) rLo rHi zLo zHi;
    letTensor hessGain : R0 :=
      ∑ᵀ over [baseGain, mode, rHi] => baseGain + (posPart (mode-2))^2/rHi;
    letTensor curlGain : R0 :=
      ∑ᵀ over [baseGain, mode, rHi] => baseGain + (posPart (mode-1))^2/rHi;
    letTensor tag : R0 :=
      ∑ᵀ over [rLo, ε] => if axis then ε - |rLo| else rLo;
    yieldTensors [hessGain,curlGain,velGain,tag]

/-- TailBudget.Holds using the three gains returned above. -/
def tailBudget : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [hessFloor,curlGradFloor,curlAbsorb,gradAbsorb,velAbsorb,gradPotential,
    velPotential,gradLeak,velLeak,globalLeak,hessGain,curlGain,velGain,ε] =>
    letTensor velCharge : R0 :=
      ∑ᵀ over [velAbsorb, velPotential, velLeak] => posPart (velAbsorb+velPotential+velLeak);
    letTensor gradCharge : R0 :=
      ∑ᵀ over [gradAbsorb, curlAbsorb, curlGradFloor, curlGain] =>
        gradAbsorb + 2*posPart (curlAbsorb-curlGradFloor*curlGain);
    letTensor margin : R0 :=
      ∑ᵀ over [hessFloor, hessGain, gradCharge, gradPotential,
        gradLeak, globalLeak, velCharge, velGain, ε] =>
        hessFloor*hessGain - (gradCharge+gradPotential+gradLeak+globalLeak+velCharge/velGain) + ε;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.ModeBounds
