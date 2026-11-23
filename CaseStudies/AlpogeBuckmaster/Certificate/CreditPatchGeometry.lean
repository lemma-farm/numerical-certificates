import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode

/-- Check the common radial endpoints, adjacent segment lengths, height and charge floor. -/
def geometryResiduals (segments : ℕ) :
    TensorMap [Vec (segments+1), R0, R0] [R0, R0, R0, R0, Vec segments] :=
  tensorMap [knots, height, chargeFloor] =>
    letTensor inner : R0 := ∑ᵀ over [knots[j] as x] => δ[j,0] * x;
    letTensor width : R0 :=
      ∑ᵀ over [knots[j] as x] => (δ[j,.integer segments] - δ[j,0]) * x;
    letTensor gaps : Vec segments :=
      ∑ᵀ (i) over [knots[j] as x] => (δ[j,i+1] - δ[j,i]) * x;
    yieldTensors [inner, width, height, chargeFloor, gaps]

end AlpogeBuckmaster.Translation.CreditPatch
