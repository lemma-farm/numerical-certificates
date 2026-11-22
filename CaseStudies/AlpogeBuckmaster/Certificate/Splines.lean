import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.Splines
open NumericalCertificates RealNode


private def falling (n : Expr V .int) : Nat → Expr V .int
  | 0 => 1
  | k + 1 => falling n k * (n - .integer k)

/-- The coefficient multiplying the n-th power after o symbolic derivatives and
substitution at a real knot. The falling factorial vanishes when n < o. -/
private def derivativeAt (n : Expr V .int) (o : Nat) (t : Expr V .real) : Expr V .real :=
  Expr.toReal (falling n o) * t ^ NatExpr.ofInt (n - .integer o)


/-- A knot vector with n intervals, in source order. Adjacent positive gaps imply
pairwise strict ordering. Both endpoint equalities use universal positive slack. -/
def meshAxis (n : Nat) :
    TensorMap [Vec (n+1), R0] [Vec n, R0, R0] :=
  tensorMap [knots, ε] =>
    letTensor gaps : Vec n :=
      ∑ᵀ (i) over [knots[j] as x] => (δ[j, i+1] - δ[j, i]) * x;
    letTensor first : R0 :=
      ∑ᵀ over [knots[j] as x, ε] => δ[j, 0] * (ε - |x|);
    letTensor last : R0 :=
      ∑ᵀ over [knots[j] as x, ε] =>
        δ[j, .integer n] * (ε - |x-1|);
    yieldTensors [gaps, first, last]

abbrev Coeffs (nt nx dt dx : Nat) : TensorTy := ⟨.complex,[nt,nx,dt+1,dx+1]⟩

/-- The three polynomial identities in IsSplineClass at a static derivative
order. Use orders 0 through a for t joins, 0 through b for x joins and parity.
The output indexes irreducible coefficient comparisons by the remaining degree. -/
def joins (nt nx dt dx o : Nat) (odd : Bool) :
    TensorMap [Coeffs nt nx dt dx, Vec (nt+1), Vec (nx+1), R0]
      [⟨.real,[nt-1,nx,dx+1]⟩, ⟨.real,[nt,nx-1,dt+1]⟩, ⟨.real,[nt,dt+1]⟩] :=
  tensorMap [coef, tKnots, xKnots, ε] =>
    letTensor tDiff : ⟨.complex,[nt-1,nx,dx+1]⟩ :=
      ∑ᵀ (i,j,q) over [coef[l,j,p,q] as c, tKnots[h] as t] =>
        c * Expr.toComplex ((δ[l, i] - δ[l, i+1]) * δ[h, i+1]
          * derivativeAt p o t);
    letTensor xDiff : ⟨.complex,[nt,nx-1,dt+1]⟩ :=
      ∑ᵀ (i,j,p) over [coef[i,l,p,q] as c, xKnots[h] as x] =>
        c * Expr.toComplex ((δ[l, j] - δ[l, j+1]) * δ[h, j+1]
          * derivativeAt q o x);
    letTensor atAxis : ⟨.complex,[nt,dt+1]⟩ :=
      ∑ᵀ (i,p) over [coef[i,j,p,q] as c] =>
        c * Expr.toComplex (δ[j, 0] * derivativeAt q o 0);
    letTensor tJoins : ⟨.real,[nt-1,nx,dx+1]⟩ :=
      ∑ᵀ (i,j,q) over [tDiff[i,j,q] as z, ε] => ε - |z|;
    letTensor xJoins : ⟨.real,[nt,nx-1,dt+1]⟩ :=
      ∑ᵀ (i,j,p) over [xDiff[i,j,p] as z, ε] => ε - |z|;
    letTensor parity : ⟨.real,[nt,dt+1]⟩ :=
      ∑ᵀ (i,p) over [atAxis[i,p] as z, ε] =>
        if decide (o % 2 = 0) == odd then ε - |z| else ε;
    yieldTensors [tJoins, xJoins, parity]


/-- Evaluate all cells of the half-domain spline at the local coordinates u,v.
For u,v in [0,1] each point lies in its cell. The t and x powers use the
global coordinates used by the original MvPolynomial pieces. At a shared edge,
use the order-zero join condition to identify the two traces. -/
def evalCells (nt nx dt dx : Nat) :
    TensorMap [Coeffs nt nx dt dx, Vec (nt+1), Vec (nx+1), R0, R0]
      [⟨.complex,[nt,nx]⟩] :=
  tensorMap [coef, tKnots, xKnots, u, v] =>
    letTensor t : Vec nt :=
      ∑ᵀ (i) over [tKnots[h] as knot, u] =>
        ((1-u) * δ[i, h] + u * δ[i+1, h]) * knot;
    letTensor x : Vec nx :=
      ∑ᵀ (j) over [xKnots[h] as knot, v] =>
        ((1-v) * δ[j, h] + v * δ[j+1, h]) * knot;
    letTensor values : ⟨.complex,[nt,nx]⟩ :=
      ∑ᵀ (i,j) over [coef[i,j,p,q] as c, t[i] as a, x[j] as b] =>
        c * Expr.toComplex ((a ^ NatExpr.ofInt p) * (b ^ NatExpr.ofInt q));
    yieldTensors [values]

/-- Spline.IsReal for finite coefficient storage, with all other coefficients
and out-of-range polynomial pieces decoded as zero. -/
def realCoefficients (nt nx dt dx : Nat) :
    TensorMap [Coeffs nt nx dt dx, R0] [⟨.real,[nt,nx,dt+1,dx+1]⟩] :=
  tensorMap [coef, ε] =>
    letTensor realEntries : ⟨.real,[nt,nx,dt+1,dx+1]⟩ :=
      ∑ᵀ (i,j,p,q) over [coef[i,j,p,q] as z, ε] => ε - |z.im|;
    yieldTensors [realEntries]

end AlpogeBuckmaster.Translation.Splines
