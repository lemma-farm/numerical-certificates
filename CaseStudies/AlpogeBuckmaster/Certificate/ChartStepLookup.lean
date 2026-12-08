import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode

-- Division is totalized, so this is one exactly when the argument is zero.
private def zeroTest (d : Expr V .real) : Expr V .real := 1 - d/d

/-- Count the interior knots at or below the query. -/
def stepIndex (n : ℕ) (k : Slot Γ (Vec (n+1))) (u : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [k[j] as b, u] =>
    let d := u-b
    (1-δ[j, 0]) * (1-δ[j, .integer n]) * zeroTest (|d|-d)

/-- Count the interior knots at or below each query and select the resulting
matrix entry. An empty matrix contracts to zero. -/
def stepLookup (nt nx : ℕ) : TensorMap [Vec (nt+1), Vec (nx+1), Mat nt nx, R0, R0] [R0] :=
  tensorMap [tk,xk,m,u,v] =>
    letTensor ti : R0 := stepIndex nt tk u;
    letTensor xi : R0 := stepIndex nx xk v;
    letTensor value : R0 :=
      ∑ᵀ over [m[i,j] as z, ti, xi] =>
        zeroTest (Expr.toReal i-ti) * zeroTest (Expr.toReal j-xi) * z;
    yieldTensors [value]

end AlpogeBuckmaster.Translation.WeightEnclosure
