import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.Adjoint
open NumericalCertificates RealNode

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
      ∑ᵀ over [form, strain, normSq, ε] => form+strain*normSq+ε;
    letTensor sumLe : R0 :=
      ∑ᵀ over [strain, cubic, weight, modelBound, ε] =>
        ε + (modelBound - (strain/weight + 2/Expr.sqrt 3*cubic/(2*Expr.sqrt weight)));
    letTensor strainSign : R0 := ∑ᵀ over [strain, ε] => strain+ε;
    letTensor cubicSign : R0 := ∑ᵀ over [cubic, ε] => cubic+ε;
    yieldTensors [strainSign,cubicSign,pointwise,sumLe]

/-- AdjointQuadraticBounded.sizeNum_nonneg and coeff_le on the adjoint set. -/
def quadratic (k : Nat) :=
  tensorMap [adjoint : Flags k, cubic : Flags k, sizeNum : Vec k, quad : Vec k,
      weight : R0, ε : R0] → [Vec k, Vec k] =>
    letTensor sign : Vec k :=
      ∑ᵀ (i) over [adjoint[i] as a, sizeNum[i] as z, ε] =>
        ε + (1 - Expr.toReal (δ[a]))*z;
    letTensor bound : Vec k :=
      ∑ᵀ (i) over [adjoint[i] as a, cubic[i] as c, sizeNum[i] as z, quad[i] as h,
        weight, ε] =>
        ε + (1 - Expr.toReal (δ[a])) * (h -
          ((1 - Expr.toReal (δ[c])) * (2/Expr.sqrt 3/weight)
          + Expr.toReal (δ[c]) * ((1/Expr.sqrt (2*Expr.pi*(2*Expr.sqrt weight)))/Expr.sqrt weight))*z);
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
      ∑ᵀ over [weight, theta, phi, flux, rem] =>
        potentialDefect weight theta phi flux rem;
    letTensor fit : R0 :=
      ∑ᵀ over [fitted[i], coord[i] as a, thetaI[i] as t, phiI[i] as p,
        fluxI[i] as f, remI[i] as r, weight] =>
          (1 - δ[fitted])*a*potentialDefect weight t p f r;
    letTensor freeSq : R0 :=
      ∑ᵀ over [fitted[i], coord[i], freeWeight[i]] =>
        δ[fitted] * (coord ^ 2 / freeWeight);
    letTensor rates : R0 :=
      ∑ᵀ over [fitted[i], periodRate[i], coord[i]] =>
        δ[fitted] * |periodRate| * coord;
    letTensor free : R0 :=
      ∑ᵀ over [freeSq, freeValue, freeDual, rates,
        timeDual, weight] => (Expr.sqrt freeSq*(freeValue+freeDual)+rates*timeDual)/Expr.sqrt weight;
    letTensor pin : R0 :=
      ∑ᵀ over [pinError, pinCoefNorm, pinRound, weight] =>
        pinError + pinCoefNorm*pinRound/Expr.sqrt weight;
    letTensor margin : R0 :=
      ∑ᵀ over [limit, centre, fit, free, pin, ε] =>
        ε + (limit - (centre+fit+free+pin));
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.Adjoint
