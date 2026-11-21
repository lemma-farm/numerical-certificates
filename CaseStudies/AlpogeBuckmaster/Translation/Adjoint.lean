import Translation.RealNode

namespace AlpogeBuckmaster.Translation.Adjoint
open NumericalCertificates RealNode

private def absR (v : Expr V .real) := Expr.sqrt (v^2)
private def potentialDefect (w theta phi flux rem : Expr V .real) :=
  Expr.sqrt (theta^2 + (w*phi + flux + rem)^2/w)

/-- Scalar and pointwise quadratic-form parts of FrozenFormBounded. The gradient
matrix is evaluated at the current (q,σ,y) by the eventual profile decoder. -/
def frozen : TensorMap [Mat 3 3, Vec 3, R0,R0,R0,R0,R0] [R0,R0,R0,R0] :=
  tensorMap [gradient, u, strain, cubic, weight, modelBound, ε] =>
    letTensor form : R0 :=
      ∑ᵀ () over [gradient[i,j] as g, u[i] as v, u[j] as w] => v*g*w;
    letTensor normSq : R0 := ∑ᵀ () over [u[i] as v] => v^2;
    letTensor pointwise : R0 :=
      ∑ᵀ () over [form[] as f, strain[] as s, normSq[] as n, ε[] as e] => f+s*n+e;
    letTensor sumLe : R0 :=
      ∑ᵀ () over [strain[] as s, cubic[] as c, weight[] as w, modelBound[] as m, ε[] as e] =>
        e + (m - (s/w + 2/Expr.sqrt 3*c/(2*Expr.sqrt w)));
    letTensor strainSign : R0 := ∑ᵀ () over [strain[] as s, ε[] as e] => s+e;
    letTensor cubicSign : R0 := ∑ᵀ () over [cubic[] as c, ε[] as e] => c+e;
    yieldTensors [strainSign,cubicSign,pointwise,sumLe]

/-- AdjointQuadraticBounded.sizeNum_nonneg and coeff_le on the adjoint set. -/
def quadratic (k : Nat) :
    TensorMap [Flags k, Flags k, Vec k, Vec k, R0, R0] [Vec k,Vec k] :=
  tensorMap [adjoint, cubic, sizeNum, quad, weight, ε] =>
    letTensor sign : Vec k :=
      ∑ᵀ (i) over [adjoint[i] as a, sizeNum[i] as z, ε[] as e] =>
        e + (1 - Expr.toReal (Expr.delta a))*z;
    letTensor bound : Vec k :=
      ∑ᵀ (i) over [adjoint[i] as a, cubic[i] as c, sizeNum[i] as z, quad[i] as h,
        weight[] as w, ε[] as e] =>
        e + (1 - Expr.toReal (Expr.delta a)) * (h -
          ((1 - Expr.toReal (Expr.delta c)) * (2/Expr.sqrt 3/w)
          + Expr.toReal (Expr.delta c) * ((1/Expr.sqrt (2*Expr.pi*(2*Expr.sqrt w)))/Expr.sqrt w))*z);
    yieldTensors [sign,bound]

/-- AdjointDefectBounded.total for one adjoint row. The centre and fitted
potential bounds are the four numbers theta, phiGrad, flux and remainder. -/
def total (k : Nat) :
    TensorMap [R0,R0,R0,R0,R0, Flags k, Vec k,Vec k,Vec k,Vec k,Vec k,Vec k,Vec k,
      R0,R0,R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [weight,theta,phi,flux,rem,fitted,coord,thetaI,phiI,fluxI,remI,freeWeight,
      periodRate,freeValue,freeDual,timeDual,pinError,pinCoefNorm,pinRound,limit,ε] =>
    letTensor centre : R0 :=
      ∑ᵀ () over [weight[] as w, theta[] as t, phi[] as p, flux[] as f, rem[] as r] =>
        potentialDefect w t p f r;
    letTensor fit : R0 :=
      ∑ᵀ () over [fitted[i] as m, coord[i] as a, thetaI[i] as t, phiI[i] as p,
        fluxI[i] as f, remI[i] as r, weight[] as w] =>
          (1 - Expr.toReal (Expr.delta m))*a*potentialDefect w t p f r;
    letTensor freeSq : R0 :=
      ∑ᵀ () over [fitted[i] as m, coord[i] as a, freeWeight[i] as w] =>
        Expr.toReal (Expr.delta m)*(a^2/w);
    letTensor rates : R0 :=
      ∑ᵀ () over [fitted[i] as m, periodRate[i] as v, coord[i] as a] =>
        Expr.toReal (Expr.delta m)*absR v*a;
    letTensor free : R0 :=
      ∑ᵀ () over [freeSq[] as s, freeValue[] as v, freeDual[] as d, rates[] as r,
        timeDual[] as t, weight[] as w] => (Expr.sqrt s*(v+d)+r*t)/Expr.sqrt w;
    letTensor pin : R0 :=
      ∑ᵀ () over [pinError[] as p, pinCoefNorm[] as n, pinRound[] as r, weight[] as w] =>
        p + n*r/Expr.sqrt w;
    letTensor margin : R0 :=
      ∑ᵀ () over [limit[] as h, centre[] as c, fit[] as f, free[] as d, pin[] as p, ε[] as e] =>
        e + (h - (c+f+d+p));
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.Adjoint
