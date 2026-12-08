import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.TreeRowConditions
open NumericalCertificates RealNode

private def indexedSquares (a : Slot Γ (Flags k)) (x : Slot Γ (Vec n)) : Step Γ R0 :=
  ∑ᵀ over [a[t] as j,x[i] as u] => δ[j,i] * u^2

private def globalQuad (A : Slot Γ (Mat n n)) (x : Slot Γ (Vec n)) : Step Γ R0 :=
  ∑ᵀ over [A[i,j] as a,x[i] as u,x[j] as v] => u * a * v

/-- The global leaf and both multiplier selectors are tested on one real tree vector. -/
def globalResidual (k n : ℕ) :
    TensorMap [Mat n n,Flags k,Flags k,R0,R0,R0,R0,Vec n,R0] [R0] :=
  tensorMap [A,κ,ζ,c,m,p,e,x,ε] =>
    letTensor a : R0 := indexedSquares κ x;
    letTensor b : R0 := indexedSquares ζ x;
    letTensor leaf : R0 := globalQuad A x;
    letTensor residual : R0 := ∑ᵀ over [a,b,c,m,p,e,leaf,ε] =>
      -(c*m^2/(4*Expr.pi)+e)*a - b/(4*Expr.pi*p) - leaf + ε;
    yieldTensors [residual]

end AlpogeBuckmaster.Translation.TreeRowConditions
