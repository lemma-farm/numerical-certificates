import Translation.RealNode

namespace AlpogeBuckmaster.Translation.Adjoint
open NumericalCertificates RealNode

private def absR (v : Expr V .real) := Expr.sqrt (v^2)
private def potentialDefect (w theta phi flux rem : Expr V .real) :=
  Expr.sqrt (theta^2 + (w*phi + flux + rem)^2/w)

/-- Scalar and pointwise quadratic-form parts of FrozenFormBounded. The gradient
matrix is evaluated at the current (q,σ,y) by the eventual profile decoder. -/
def frozen :=
  tensorMap [gradient : Mat 3 3, u : Vec 3, strain : R0, cubic : R0,
      weight : R0, modelBound : R0, ε : R0] → [R0, R0, R0, R0] =>
    letTensor form : R0 :=
      ∑ᵀ over [gradient[i,j] as g, u[i] as v, u[j] as w] => v*g*w;
    letTensor normSq : R0 := ∑ᵀ over [u[i] as v] => v^2;
    letTensor pointwise : R0 :=
      ∑ᵀ over [form[] as f, strain[] as s, normSq[] as n, ε[] as e] => f+s*n+e;
    letTensor sumLe : R0 :=
      ∑ᵀ over [strain[] as s, cubic[] as c, weight[] as w, modelBound[] as m, ε[] as e] =>
        e + (m - (s/w + 2/Expr.sqrt 3*c/(2*Expr.sqrt w)));
    letTensor strainSign : R0 := ∑ᵀ over [strain[] as s, ε[] as e] => s+e;
    letTensor cubicSign : R0 := ∑ᵀ over [cubic[] as c, ε[] as e] => c+e;
    yieldTensors [strainSign,cubicSign,pointwise,sumLe]

/-- AdjointQuadraticBounded.sizeNum_nonneg and coeff_le on the adjoint set. -/
def quadratic (k : Nat) :=
  tensorMap [adjoint : Flags k, cubic : Flags k, sizeNum : Vec k, quad : Vec k,
      weight : R0, ε : R0] → [Vec k, Vec k] =>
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
def total (k : Nat) :=
  tensorMap [weight : R0, theta : R0, phi : R0, flux : R0, rem : R0,
      fitted : Flags k, coord : Vec k, thetaI : Vec k, phiI : Vec k, fluxI : Vec k,
      remI : Vec k, freeWeight : Vec k, periodRate : Vec k, freeValue : R0,
      freeDual : R0, timeDual : R0, pinError : R0, pinCoefNorm : R0, pinRound : R0,
      limit : R0, ε : R0] → [R0] =>
    letTensor centre : R0 :=
      ∑ᵀ over [weight[] as w, theta[] as t, phi[] as p, flux[] as f, rem[] as r] =>
        potentialDefect w t p f r;
    letTensor fit : R0 :=
      ∑ᵀ over [fitted[i], coord[i] as a, thetaI[i] as t, phiI[i] as p,
        fluxI[i] as f, remI[i] as r, weight[] as w] =>
          (1 - isZero fitted)*a*potentialDefect w t p f r;
    letTensor freeSq : R0 :=
      ∑ᵀ over [fitted[i], coord[i], freeWeight[i]] =>
        isZero fitted * (coord ^ 2 / freeWeight);
    letTensor rates : R0 :=
      ∑ᵀ over [fitted[i], periodRate[i], coord[i]] =>
        isZero fitted * absR periodRate * coord;
    letTensor free : R0 :=
      ∑ᵀ over [freeSq[] as s, freeValue[] as v, freeDual[] as d, rates[] as r,
        timeDual[] as t, weight[] as w] => (Expr.sqrt s*(v+d)+r*t)/Expr.sqrt w;
    letTensor pin : R0 :=
      ∑ᵀ over [pinError[] as p, pinCoefNorm[] as n, pinRound[] as r, weight[] as w] =>
        p + n*r/Expr.sqrt w;
    letTensor margin : R0 :=
      ∑ᵀ over [limit[] as h, centre[] as c, fit[] as f, free[] as d, pin[] as p, ε[] as e] =>
        e + (h - (c+f+d+p));
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.Adjoint
