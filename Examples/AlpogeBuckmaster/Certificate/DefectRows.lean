import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.DefectRows

open NumericalCertificates RealNode

def weightedCapsSq (weight cap : Slot Γ (Vec m)) : Step Γ R0 :=
  ∑ᵀ over [weight[i], cap[i]] => weight * cap ^ 2

/-- Compare the actual row-weighted sum of squared pairing caps with a budget.
The separate sign residual allows recovery of the weak norm bound. -/
def rowBudget (m : ℕ) : TensorMap [Vec m, Vec m, R0, R0] [R0, R0] :=
  tensorMap [weight, cap, budget, ε] =>
    letTensor charge : R0 := weightedCapsSq weight cap;
    letTensor sign : R0 := ∑ᵀ over [budget, ε] => budget + ε;
    letTensor margin : R0 := ∑ᵀ over [charge, budget, ε] => budget ^ 2 - charge + ε;
    yieldTensors [sign, margin]

end AlpogeBuckmaster.Translation.DefectRows
