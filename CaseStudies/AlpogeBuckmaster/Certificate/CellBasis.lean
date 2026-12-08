import Certificate.EnergyLeafLowSlots
import Certificate.ComplexNode

namespace AlpogeBuckmaster.Translation.CellBasis
open NumericalCertificates RealNode EnergyLeaf

abbrev Args (q : ℕ) := [BasisCoefficients q,R0,R0,R0]

/-- Compute all weighted Gram entries once by the same exact moments used
by the energy leaf. Shift zero is the uniform weight and shift one is radial. -/
def moments (q shift : ℕ) : TensorMap (Args q) [⟨.real,[q+1,q+1,1]⟩,R0] :=
  tensorMap [c,a,b,ε] =>
    letTensor gram : ⟨.real,[q+1,q+1,1]⟩ := axisSlotPairing q 0 shift c a b;
    yieldTensors [gram,ε]

def gramMargin (q : ℕ) : TensorMap [⟨.real,[q+1,q+1,1]⟩,R0] [Mat (q+1) (q+1)] :=
  tensorMap [gram,ε] =>
    letTensor margin : Mat (q+1) (q+1) :=
      ∑ᵀ (i,j) over [gram[i,j,k] as g, ε] => ε-|g-Expr.toReal δ[i,j]|;
    yieldTensors [margin]

def triangle (i j : Fin (q+1)) : TensorMap (Args q) [R0] :=
  tensorMap [c,_a,_b,ε] =>
    letTensor val : R0 := ∑ᵀ over [c[k,l] as x] => x*δ[.integer i.val,k]*δ[.integer j.val,l];
    letTensor margin : R0 := ∑ᵀ over [val,ε] => if i = j then val else ε-|val|;
    yieldTensors [margin]

/-- Only diagonal and strictly upper entries have an additional sign or zero check. -/
def checks (q shift : ℕ) : List (Region (BasisCoefficients q) [R0,R0,R0]) :=
  let gram : Region (BasisCoefficients q) [R0,R0,R0] :=
    ⟨[[q+1,q+1]], (moments q shift).pipeMaps (gramMargin q)⟩
  gram :: (List.finRange (q+1)).flatMap (fun i =>
    ((List.finRange (q+1)).filter (i ≤ ·)).map (fun j => ⟨[[]], triangle i j⟩))

end AlpogeBuckmaster.Translation.CellBasis
