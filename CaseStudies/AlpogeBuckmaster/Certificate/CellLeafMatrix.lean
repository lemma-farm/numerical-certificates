import Certificate.EnergyLeafLowSlots

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates EnergyLeaf

/-- Evaluate every entry of the local matrix in physical radial and height coordinates. -/
def evaluate (dr dz : Nat) : TensorMap [LocalCoefficients dr dz, R0, R0] [⟨.complex, [12,12]⟩] :=
  tensorMap [field, r, z] =>
    letTensor matrix : ⟨.complex, [12,12]⟩ :=
      ∑ᵀ (i,j) over [field[i,j,k,l] as c, r, z] =>
        c * Expr.toComplex r ^ NatExpr.ofInt k * Expr.toComplex z ^ NatExpr.ofInt l;
    yieldTensors [matrix]

/-- Check the coefficient against the conjugate of its transposed entry at the same degree. -/
def hermitian (dr dz : Nat) :
    TensorMap [LocalCoefficients dr dz, R0] [⟨.real, [12,12,dr+1,dz+1]⟩] :=
  tensorMap [field, ε] =>
    letTensor margin : ⟨.real, [12,12,dr+1,dz+1]⟩ :=
      ∑ᵀ (i,j,k,l) over [field[i,j,k,l] as c, field[j,i,k,l] as d, ε] =>
        ε - |c - Expr.pair d.re (-d.im)|;
    yieldTensors [margin]

end AlpogeBuckmaster.Translation.CellLeaf
