import Certificate.CellMesh
import Certificate.EnergyLeafLowSlots
import Certificate.WeightEnclosure

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates RealNode ComplexNode

/-- The local matrix and the six box penalties are indexed by the resolved label.
Floors and absorption coefficients use a common row for the two signs. -/
structure ModeField (P : TensorTy) where
  dr : ℕ
  dz : ℕ
  coefficients : TensorMap [P] [EnergyLeaf.LocalCoefficients dr dz]
  penalties : TensorMap [P] [Vec 6]

structure Layout (P : TensorTy) (n : ℕ) where
  mesh : CellMesh.Layout n
  floors : (K : Fin n) → {i // i ∈ (mesh.cells K).resolved.image WeightEnclosure.labelRepresentative} →
    TensorMap [P] [Vec 5]
  field : (K : Fin n) → {i // i ∈ (mesh.cells K).resolved} → ModeField P

/-- Nonnegative curl-Hessian floor uses the same positive slack as the other
weak inequalities. The ordinary Hessian floor must be strictly positive. -/
def floorSigns : TensorMap [Vec 5,R0] [R0,R0] :=
  tensorMap [f,ε] =>
    letTensor h : R0 := ∑ᵀ over [f[j] as x] => δ[j,0]*x;
    letTensor c : R0 := ∑ᵀ over [f[j] as x] => δ[j,1]*x;
    letTensor margin : R0 := ∑ᵀ over [c,ε] => c+ε;
    yieldTensors [h,margin]

end AlpogeBuckmaster.Translation.CellLeaf
