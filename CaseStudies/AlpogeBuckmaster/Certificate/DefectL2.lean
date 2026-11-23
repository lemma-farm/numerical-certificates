import Certificate.ActuatorEnergy

namespace AlpogeBuckmaster.Translation.DefectL2
open NumericalCertificates

/-- Charge the full interior ball and the separately certified exterior. -/
def budget : TensorMap [R0, R0, R0, R0, R0] [R0, R0, R0] :=
  tensorMap [radius, height, exterior, bound, ε] =>
    letTensor heightSign : R0 := ∑ᵀ over [height, ε] => height + ε;
    letTensor boundSign : R0 := ∑ᵀ over [bound, ε] => bound + ε;
    letTensor margin : R0 := ∑ᵀ over [radius, height, exterior, bound, ε] =>
      bound ^ 2 - (radius ^ 3 * (Expr.pi * 4 / 3) * height ^ 2 + exterior ^ 2) + ε;
    yieldTensors [heightSign, boundSign, margin]

end AlpogeBuckmaster.Translation.DefectL2
