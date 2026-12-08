import Certificate.DefectRows
import Certificate.CreditTestForm

namespace AlpogeBuckmaster.Translation.DefectRows
open NumericalCertificates RealNode

/-- Bound the inverse Gram quadratic form on the generator-pairing box. -/
def inverseCharge (inverse : Slot Γ (Mat rows rows)) (cap : Slot Γ (Vec rows)) : Step Γ R0 :=
  ∑ᵀ over [inverse[i,j] as a, cap[i] as x, cap[j] as y] => |a| * x * y

/-- The scale is the paper's checked row bound. Its square bounds every row weight. -/
def normalizedBudget (rows : ℕ) :
    TensorMap [Mat rows rows, Vec rows, R0, R0, R0] [R0, R0] :=
  tensorMap [inverse, cap, scale, bound, ε] =>
    letTensor charge : R0 := inverseCharge inverse cap;
    letTensor sign : R0 := ∑ᵀ over [bound, ε] => bound + ε;
    letTensor margin : R0 := ∑ᵀ over [charge, scale, bound, ε] => bound ^ 2 - scale ^ 2 * charge + ε;
    yieldTensors [sign, margin]

end AlpogeBuckmaster.Translation.DefectRows
