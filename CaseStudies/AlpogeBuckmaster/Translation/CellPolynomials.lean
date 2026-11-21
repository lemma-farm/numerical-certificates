import Translation.Scalars

namespace AlpogeBuckmaster.Translation.CellPolynomials
open NumericalCertificates

private def refCoord (x lo hi : Expr V .real) := (2*x - lo - hi) / (hi - lo)

abbrev C0 : TensorTy := ⟨.complex, []⟩

/-- CellPoly.eval on a physical cell. The table axes are the two monomial degrees. -/
def evaluate (deg : Nat) :
    TensorMap [⟨.complex,[deg+1,deg+1]⟩, R0, R0, R0, R0, R0, R0] [C0] :=
  tensorMap [coef, rLo, rHi, zLo, zHi, r, z] =>
    letTensor u : R0 := ∑ᵀ () over [r[] as x, rLo[] as l, rHi[] as h] => refCoord x l h;
    letTensor v : R0 := ∑ᵀ () over [z[] as x, zLo[] as l, zHi[] as h] => refCoord x l h;
    letTensor value : C0 :=
      ∑ᵀ () over [coef[i,j] as a, u[] as x, v[] as y] =>
        a * Expr.toComplex (x ^ NatExpr.ofInt i) * Expr.toComplex (y ^ NatExpr.ofInt j);
    yieldTensors [value]

/-- Exact integral of u^n over [-1,1] for nonnegative integer n. -/
private def moment (n : Expr V .int) : Expr V .real :=
  2 * Expr.toReal (Expr.delta (n % 2)) / Expr.toReal (n + 1)

/-- RowValues.testBlockMatrix on a rectangle with increasing endpoints.
The shape axes of coef are test, vector component, radial degree, vertical degree.
Different degrees may be padded with zero coefficients. The (i,j) entry uses
test j times conjugate test i, and the cylindrical measure contributes r. -/
def testBlockMatrix (tests dr dz : Nat) :
    TensorMap [⟨.complex,[tests,3,dr+1,dz+1]⟩, R0, R0, R0, R0]
      [⟨.complex,[tests,tests]⟩] :=
  tensorMap [coef, rLo, rHi, zLo, zHi] =>
    letTensor radial : ⟨.real,[dr+1,dr+1]⟩ :=
      ∑ᵀ (p,q) over [rLo[] as l, rHi[] as h] =>
        ((h-l)/2) * (((h+l)/2) * moment (p+q) + ((h-l)/2) * moment (p+q+1));
    letTensor vertical : ⟨.real,[dz+1,dz+1]⟩ :=
      ∑ᵀ (p,q) over [zLo[] as l, zHi[] as h] => ((h-l)/2) * moment (p+q);
    letTensor gram : ⟨.complex,[tests,tests]⟩ :=
      ∑ᵀ (i,j) over [coef[j,c,p,s] as a, coef[i,c,q,t] as b,
        radial[p,q] as u, vertical[s,t] as v] =>
          a * Expr.pair b.re (-b.im) * Expr.toComplex (u*v);
    yieldTensors [gram]

end AlpogeBuckmaster.Translation.CellPolynomials
