import Certificate.JetInterior

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode

/-- Exact indicator of the nonnegative half-line, including zero. -/
def nonnegativeSide (u : Expr V .real) : Expr V .real := 1 - (|u|-u)/(2*|u|)

/-- Interior breakpoints select the cell to their right. The first and last
cells extend past the two endpoints, as in the paper's evalHalf. -/
def selectedMask (cells : ℕ) (i : Expr V .int) (lo hi z : Expr V .real) : Expr V .real :=
  let l := nonnegativeSide (z-lo)
  let h := nonnegativeSide (z-hi)
  l + δ[i,0] * (1-l) - (1-δ[i,.integer ((cells-1 : ℕ) : ℤ)]) * h

def selectedBasis (a : Axis) (order : ℕ) (knots : Slot Γ (Vec (a.cells+1))) (z : Slot Γ R0) :
    Step Γ (Vec a.width) :=
  ∑ᵀ (p) over [knots[i] as lo,knots[j] as hi,z] =>
    δ[j,i+1] * (selectedMask a.cells i lo hi z *
      basis a order i p lo hi ((z-lo)/(hi-lo)))

/-- A selected polynomial partial at physical coordinates, including the
exact trace at a breakpoint. -/
def selectedDerivative (t x : Axis) (dt dx : ℕ) :
    TensorMap [Data t x,R0,R0] [⟨.complex,[]⟩] :=
  tensorMap [w,u,v] =>
    letTensor tKnots : Vec (t.cells+1) := knots t 0 w;
    letTensor xKnots : Vec (x.cells+1) := knots x (t.cells+1) w;
    letTensor tBasis : Vec t.width := selectedBasis t dt tKnots u;
    letTensor xBasis : Vec x.width := selectedBasis x dx xKnots v;
    letTensor c : ⟨.complex,[t.width,x.width]⟩ := coefficients t x w;
    letTensor out : ⟨.complex,[]⟩ :=
      ∑ᵀ over [c[i,j] as a,tBasis[i] as b,xBasis[j] as d] => a*Expr.toComplex (b*d);
    yieldTensors [out]

end AlpogeBuckmaster.Translation.JetSpline
