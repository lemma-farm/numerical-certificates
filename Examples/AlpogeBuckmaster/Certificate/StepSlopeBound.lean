import Certificate.StepPhase

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode

/-- On the unit chart interval each cell's monomials have magnitude at most one.
Compute a sufficient bound for the scaled moving-phase slope on each cell. -/
def slopeBounds (n d : ℕ) : TensorMap [Data n d] [Vec (n+2)] :=
  tensorMap [w] =>
    letTensor coeff : Mat (n+2) (d+1) := coeffSlot (n:=n) (d:=d) w;
    letTensor bounds : Vec (n+2) := ∑ᵀ (j) over [coeff[j,p]] => |coeff|;
    yieldTensors [bounds]

end AlpogeBuckmaster.Translation.StepPhase
