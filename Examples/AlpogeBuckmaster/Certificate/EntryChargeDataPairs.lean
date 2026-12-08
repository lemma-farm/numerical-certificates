import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.EntryChargeData
open NumericalCertificates RealNode

/-- Strict slack weights and a weak κ-cost bound for one cell. -/
def pairSlackResiduals (count : ℕ) : TensorMap [Vec count, R0, R0] [Vec count, R0] :=
  tensorMap [weights, cost, ε] =>
    letTensor bound : R0 := ∑ᵀ over [cost, ε] => cost + ε;
    yieldTensors [weights, bound]

end AlpogeBuckmaster.Translation.EntryChargeData
