import Certificate.Scalars

namespace AlpogeBuckmaster.Translation.CellPolynomials
open NumericalCertificates

private def refCoord (x lo hi : Expr V .real) := (2*x - lo - hi) / (hi - lo)

abbrev C0 : TensorTy := ⟨.complex, []⟩

/-- CellPoly.eval on a physical cell. The table axes are the two monomial degrees. -/
def evaluate (deg : Nat) :
    TensorMap [⟨.complex,[deg+1,deg+1]⟩, R0, R0, R0, R0, R0, R0] [C0] :=
  tensorMap [coef, rLo, rHi, zLo, zHi, r, z] =>
    letTensor u : R0 := ∑ᵀ over [r, rLo, rHi] => refCoord r rLo rHi;
    letTensor v : R0 := ∑ᵀ over [z, zLo, zHi] => refCoord z zLo zHi;
    letTensor value : C0 :=
      ∑ᵀ over [coef[i,j] as a, u, v] =>
        a * Expr.toComplex (u ^ NatExpr.ofInt i) * Expr.toComplex (v ^ NatExpr.ofInt j);
    yieldTensors [value]

/-- Exact integral of u^n over [-1,1] for nonnegative integer n. -/
def moment (n : Expr V .int) : Expr V .real :=
  2 * Expr.toReal (δ[n % 2]) / Expr.toReal (n + 1)

/-- The radial moment includes the cylindrical Jacobian r. -/
def radialMoments (degree : Nat) (lo hi : Slot Γ R0) : Step Γ ⟨.real,[degree+1,degree+1]⟩ :=
  ∑ᵀ (p,q) over [lo,hi] =>
    ((hi-lo)/2) * (((hi+lo)/2) * moment (p+q) + ((hi-lo)/2) * moment (p+q+1))

def verticalMoments (degree : Nat) (lo hi : Slot Γ R0) : Step Γ ⟨.real,[degree+1,degree+1]⟩ :=
  ∑ᵀ (p,q) over [lo,hi] => ((hi-lo)/2) * moment (p+q)

/-- RowValues.testBlockMatrix on a rectangle with increasing endpoints.
The shape axes of coef are test, vector component, radial degree, vertical degree.
Different degrees may be padded with zero coefficients. The (i,j) entry uses
test j times conjugate test i, and the cylindrical measure contributes r. -/
def testBlockMatrix (tests dr dz : Nat) :
    TensorMap [⟨.complex,[tests,3,dr+1,dz+1]⟩, R0, R0, R0, R0]
      [⟨.complex,[tests,tests]⟩] :=
  tensorMap [coef, rLo, rHi, zLo, zHi] =>
    letTensor radial : ⟨.real,[dr+1,dr+1]⟩ := radialMoments dr rLo rHi;
    letTensor vertical : ⟨.real,[dz+1,dz+1]⟩ := verticalMoments dz zLo zHi;
    letTensor gram : ⟨.complex,[tests,tests]⟩ :=
      ∑ᵀ (i,j) over [coef[j,c,p,s] as a, coef[i,c,q,t] as b,
        radial[p,q] as u, vertical[s,t] as v] =>
          a * Expr.pair b.re (-b.im) * Expr.toComplex (u*v);
    yieldTensors [gram]

end AlpogeBuckmaster.Translation.CellPolynomials
