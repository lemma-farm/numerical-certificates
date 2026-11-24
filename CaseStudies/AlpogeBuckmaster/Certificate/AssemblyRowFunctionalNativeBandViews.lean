import Certificate.AssemblyRowFunctionalNativeBand

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeBand

open NumericalCertificates RealNode ComplexNode

/-- Gather a contiguous polynomial component with its zero-label or conjugate orientation. -/
def orientedMatrix (offset : ℕ) (realMode sameLabel : Bool) :
    TensorMap [CVec total] [CoefficientTable d] :=
  tensorMap [w] =>
    letTensor p : CoefficientTable d := ∑ᵀ (i,j) over [w[h] as z] =>
      δ[h,Expr.integer offset+i*Expr.integer (d+1)+j] *
        (if realMode then Expr.pair z.re 0 else if sameLabel then z else Expr.pair z.re (-z.im));
    yieldTensors [p]

end AlpogeBuckmaster.Translation.AssemblyRows.NativeBand
