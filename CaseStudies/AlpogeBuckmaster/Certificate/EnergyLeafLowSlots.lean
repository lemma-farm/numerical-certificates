import Certificate.Scalars

namespace AlpogeBuckmaster.Translation.EnergyLeaf
open NumericalCertificates

abbrev LocalCoefficients (dr dz : Nat) : TensorTy := ⟨.complex,[12,12,dr+1,dz+1]⟩
abbrev BasisCoefficients (q : Nat) : TensorTy := ⟨.real,[q+1,q+1]⟩
abbrev SlotGram (q : Nat) : TensorTy := ⟨.complex,[12,q+1,q+1,12,q+1,q+1]⟩

private def physicalMoment (a b : Expr V .real) (n : Expr V .int) : Expr V .real :=
  (b ^ NatExpr.ofInt (n+1) - a ^ NatExpr.ofInt (n+1)) / Expr.toReal (n+1)

/-- The shift is one for the cylindrical radial factor and zero for height. -/
def axisSlotPairing (q d shift : Nat) (coef : Slot Γ (BasisCoefficients q))
    (lo hi : Slot Γ R0) : Step Γ ⟨.real,[q+1,q+1,d+1]⟩ :=
  ∑ᵀ (j,k,p) over [coef[j,s] as c, coef[k,t] as e, lo, hi] =>
    (c*e) * physicalMoment lo hi (s+t+p+.integer shift)

/-- Integrate the local matrix field against pairs of basis functions with physical
monomial coefficients. The axes are component, radial index, height index for
the first slot, followed by the same indices for the second slot. -/
def localSlotGram (q dr dz : Nat) :
    TensorMap [LocalCoefficients dr dz, BasisCoefficients q, BasisCoefficients q, R0,R0,R0,R0]
      [SlotGram q] :=
  tensorMap [field, rad, height, rLo, rHi, zLo, zHi] =>
    letTensor radial : ⟨.real,[q+1,q+1,dr+1]⟩ := axisSlotPairing q dr 1 rad rLo rHi;
    letTensor vertical : ⟨.real,[q+1,q+1,dz+1]⟩ := axisSlotPairing q dz 0 height zLo zHi;
    letTensor gram : SlotGram q :=
      ∑ᵀ (i,j,l,i',j',l') over [field[i,i',p,s] as c, radial[j,j',p] as r,
        vertical[l,l',s] as z] => c * Expr.toComplex (r*z);
    yieldTensors [gram]

end AlpogeBuckmaster.Translation.EnergyLeaf
