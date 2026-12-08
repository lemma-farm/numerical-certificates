import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode

/-- This indicator is exact strictly on either side of zero. At a knot it
returns one half, so derivative queries must use an open cell. -/
def positiveSide (u : Expr V .real) : Expr V .real := (1+u/|u|)/2

def interiorBasis (a : Axis) (order : ℕ) (knots : Slot Γ (Vec (a.cells+1))) (z : Slot Γ R0) :
    Step Γ (Vec a.width) :=
  ∑ᵀ (p) over [knots[i] as l,knots[j] as h,z] =>
    δ[j,i+1] * ((positiveSide (z-l)-positiveSide (z-h)) *
      basis a order i p l h ((z-l)/(h-l)))

/-- Mixed partial of any static order at a physical point away from knots.
Each chart uses its own ordered knot vector. -/
def interiorDerivative (t x : Axis) (dt dx : ℕ) :
    TensorMap [Data t x,R0,R0] [⟨.complex,[]⟩] :=
  tensorMap [w,u,v] =>
    letTensor tKnots : Vec (t.cells+1) := knots t 0 w;
    letTensor xKnots : Vec (x.cells+1) := knots x (t.cells+1) w;
    letTensor tBasis : Vec t.width := interiorBasis t dt tKnots u;
    letTensor xBasis : Vec x.width := interiorBasis x dx xKnots v;
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := coefficients t x w;
    letTensor out : ⟨.complex,[]⟩ :=
      ∑ᵀ over [c[i,j] as a,tBasis[i] as b,xBasis[j] as d] => a*Expr.toComplex (b*d);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.JetSpline
