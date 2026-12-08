import Certificate.AssemblyRowFunctionalNativeProjectionProgram

namespace AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
open NumericalCertificates AssemblyGamma
open ComplexNode (CMat)

def lowSlice (m rows side d : ℕ) (mode : Fin m) (row : Fin rows) (slot : Fin 12) :
    TensorMap [⟨.complex,[m,rows,12,side,side]⟩] [PolyColumns 1 1 d] :=
  tensorMap [low] =>
    letTensor col : PolyColumns 1 1 d :=
      ∑ᵀ (r,c,a,b) over [low[u,i,j,a,b]] =>
        δ[u,.integer mode.val] * δ[i,.integer row.val] * δ[j,.integer slot.val] * low;
    yieldTensors [col]

/-- Both exponent coordinates are selected, so a missing padded power cannot alias another address. -/
def inverseSlice (m side d : ℕ) (mode : Fin m) (kind : Fin 2) :
    TensorMap [⟨.complex,[m,2,side*side,side*side]⟩] [CMat (powerCount d) (powerCount d)] :=
  tensorMap [inv] =>
    letTensor matrix : CMat (powerCount d) (powerCount d) :=
      ∑ᵀ (i,j) over [inv[h,k,u,v]] =>
        let stride := Expr.integer (d+1)
        let capacity := Expr.integer side
        δ[h,.integer mode.val] * δ[k,.integer kind.val] *
          δ[i/stride,u/capacity] * δ[i%stride,u%capacity] *
          δ[j/stride,v/capacity] * δ[j%stride,v%capacity] * inv;
    yieldTensors [matrix]

end AlpogeBuckmaster.Translation.AssemblyRows.ProjectionProgram
