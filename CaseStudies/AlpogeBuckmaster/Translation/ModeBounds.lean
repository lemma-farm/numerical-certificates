import Translation.Scalars

namespace AlpogeBuckmaster.Translation.ModeBounds
open NumericalCertificates

private def posPart (v : Expr V .real) := (v + Expr.sqrt (v ^ 2)) / 2
private def negPart (v : Expr V .real) := v - posPart v
private def gain (k r shift : Expr V .real) := (posPart (k-shift)) ^ 2 / r ^ 2

/-- PointCoef.PassesTest, Appendix B.29. All five weak comparisons are evaluated
at the same mode, radius and shift. The caller supplies the coefficients of that
point, after charging where the original condition calls for it. -/
def pointTest : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0] :=
  tensorMap [hess, curlGrad, curl, grad, vel, cross, k, r, shift, ε] =>
    letTensor gain1 : R0 := ∑ᵀ () over [k[] as m, r[] as x] => gain m x 1;
    letTensor gain2 : R0 := ∑ᵀ () over [k[] as m, r[] as x] => gain m x 2;
    letTensor curlWithGain : R0 :=
      ∑ᵀ () over [curl[] as c, curlGrad[] as d, gain1[] as a] => c + d*a;
    letTensor f1 : R0 :=
      ∑ᵀ () over [grad[] as g, curlWithGain[] as c, hess[] as h, gain2[] as a, shift[] as t] =>
        g + 2*negPart c + h*a - t;
    letTensor f0 : R0 := ∑ᵀ () over [vel[] as v, shift[] as t, gain1[] as a] => v + t*a;
    letTensor hessLe : R0 := ∑ᵀ () over [hess[] as h, ε[] as e] => e+h;
    letTensor shiftLe : R0 := ∑ᵀ () over [shift[] as t, ε[] as e] => e+t;
    letTensor gradLe : R0 := ∑ᵀ () over [f1[] as g, ε[] as e] => e+g;
    letTensor velLe : R0 := ∑ᵀ () over [f0[] as v, ε[] as e] => e+v;
    letTensor disc : R0 :=
      ∑ᵀ () over [f1[] as g, f0[] as v, cross[] as c, ε[] as e] => e + (4*g*v - c^2);
    yieldTensors [hessLe,shiftLe,gradLe,velLe,disc]

/-- PointCoef.withStretch, including both wave-gradient charges. -/
def withStretch : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0]
    [R0,R0,R0,R0,R0,R0] :=
  tensorMap [hess, curlGrad, curl, grad, vel, cross, stretch, strain, meanGrad,
      waveGrad, len, curlCharge, gradCharge, velCharge] =>
    letTensor c : R0 := ∑ᵀ () over [curl[] as a, strain[] as b, curlCharge[] as d] => a-b-d;
    letTensor g : R0 :=
      ∑ᵀ () over [grad[] as a, stretch[] as s, waveGrad[] as b, len[] as l, gradCharge[] as d] =>
        a - s/2*b*l - d;
    letTensor v : R0 :=
      ∑ᵀ () over [vel[] as a, stretch[] as s, waveGrad[] as b, len[] as l, velCharge[] as d] =>
        a - s/2*b/l - d;
    letTensor z : R0 :=
      ∑ᵀ () over [cross[] as a, stretch[] as s, meanGrad[] as b] => a+s*b;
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
      ∑ᵀ () over [rLo[] as l, rHi[] as h, zLo[] as b, zHi[] as t] =>
        leastEigen axis (Expr.toReal (.integer Q)) l h b t;
    letTensor baseGain : R0 :=
      ∑ᵀ () over [rLo[] as l, rHi[] as h, zLo[] as b, zHi[] as t] =>
        (if axis then 1 else l) * leastEigen axis (Expr.toReal (.integer (Int.ofNat (Q+1)))) l h b t;
    letTensor hessGain : R0 :=
      ∑ᵀ () over [baseGain[] as g, mode[] as k, rHi[] as h] => g + (posPart (k-2))^2/h;
    letTensor curlGain : R0 :=
      ∑ᵀ () over [baseGain[] as g, mode[] as k, rHi[] as h] => g + (posPart (k-1))^2/h;
    letTensor tag : R0 :=
      ∑ᵀ () over [rLo[] as l, ε[] as e] => if axis then e - Expr.sqrt (l^2) else l;
    yieldTensors [hessGain,curlGain,velGain,tag]

/-- TailBudget.Holds using the three gains returned above. -/
def tailBudget : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [hessFloor,curlGradFloor,curlAbsorb,gradAbsorb,velAbsorb,gradPotential,
    velPotential,gradLeak,velLeak,globalLeak,hessGain,curlGain,velGain,ε] =>
    letTensor velCharge : R0 :=
      ∑ᵀ () over [velAbsorb[] as a, velPotential[] as p, velLeak[] as l] => posPart (a+p+l);
    letTensor gradCharge : R0 :=
      ∑ᵀ () over [gradAbsorb[] as g, curlAbsorb[] as a, curlGradFloor[] as f, curlGain[] as c] =>
        g + 2*posPart (a-f*c);
    letTensor margin : R0 :=
      ∑ᵀ () over [hessFloor[] as h, hessGain[] as g, gradCharge[] as c, gradPotential[] as p,
        gradLeak[] as l, globalLeak[] as b, velCharge[] as v, velGain[] as lam, ε[] as e] =>
        h*g - (c+p+l+b+v/lam) + e;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.ModeBounds
