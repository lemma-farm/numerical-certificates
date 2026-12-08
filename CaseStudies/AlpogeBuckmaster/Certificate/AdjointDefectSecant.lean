import Certificate.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode

def secantDifference (gradient difference : Slot Γ (Mat 3 3)) : Step Γ R0 :=
  ∑ᵀ over [gradient[a,b] as g,difference[a,b] as d] => (g-d)^2

/-- Columns of the difference table hold the two field evaluations separated
by the same positive physical step, divided by that step. -/
def secantMargin : TensorMap [Mat 3 3,Mat 3 3,R0,R0] [R0] :=
  tensorMap [gradient,difference,cap,ε] =>
    letTensor density : R0 := secantDifference gradient difference;
    letTensor out : R0 := ∑ᵀ over [density,cap,ε] => cap-density+ε;
    yieldTensors [out]

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
