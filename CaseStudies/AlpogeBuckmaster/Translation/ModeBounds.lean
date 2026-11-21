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

end AlpogeBuckmaster.Translation.ModeBounds
