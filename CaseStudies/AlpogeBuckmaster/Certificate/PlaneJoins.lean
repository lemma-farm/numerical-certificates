import Certificate.Splines

namespace AlpogeBuckmaster.Translation.PlaneJoins
open NumericalCertificates Splines

/-- The order `o` jet at transverse coordinate zero, divided by `o!`,
reads the coefficient of `x^o` from the first transverse cell. -/
def traceTable (coef : Slot Γ (Coeffs nt nx dt dx)) (a : ℕ) :
    Step Γ ⟨.complex, [nt, dt+1, a+1]⟩ :=
  ∑ᵀ (i,p,o) over [coef[i,j,p,q] as c] => c * δ[j,0] * δ[q,o]

/-- One residual for every radial cell, radial degree and derivative order
through `a`. The lower chart uses the reflected transverse coordinate. -/
def residuals (nt nu nl dt du dl a : ℕ) :
    TensorMap [Coeffs nt nu dt du, Coeffs nt nl dt dl, R0]
      [⟨.real, [nt, dt+1, a+1]⟩] :=
  tensorMap [upper, lower, ε] =>
    letTensor u : ⟨.complex, [nt, dt+1, a+1]⟩ := traceTable upper a;
    letTensor l : ⟨.complex, [nt, dt+1, a+1]⟩ := traceTable lower a;
    letTensor checks : ⟨.real, [nt, dt+1, a+1]⟩ :=
      ∑ᵀ (i,p,o) over [u[i,p,o] as z, l[i,p,o] as w, ε] =>
        ε - |z - Expr.powNat (-1) (NatExpr.ofInt o) * w|;
    yieldTensors [checks]

end AlpogeBuckmaster.Translation.PlaneJoins
