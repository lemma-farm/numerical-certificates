import Certificate.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode

/-- Azimuthal and radial contributions to the real phase gradient and mixed derivative. -/
def cartesianPhaseRates (m : ℤ) :
    TensorMap [R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0] :=
  tensorMap [av,aw,avw,lv,lw,lvw,slope,slopeT,tv] =>
    letTensor dv : R0 := ∑ᵀ over [av,lv,slope] => Expr.toReal (.integer m)*av + slope*lv;
    letTensor dw : R0 := ∑ᵀ over [aw,lw,slope] => Expr.toReal (.integer m)*aw + slope*lw;
    letTensor dvw : R0 := ∑ᵀ over [avw,lvw,slope,slopeT,tv,lw] =>
      Expr.toReal (.integer m)*avw + slope*lvw + slopeT*tv*lw;
    yieldTensors [dv,dw,dvw]

/-- The exponential phase and its Cartesian derivatives in directions v and w. -/
def cartesianPhaseHess : TensorMap [C0,R0,R0,R0] [C0,C0,C0,C0] :=
  tensorMap [z,dv,dw,dvw] =>
    letTensor zv : C0 := ∑ᵀ over [z,dv] => z * Expr.pair 0 dv;
    letTensor zw : C0 := ∑ᵀ over [z,dw] => z * Expr.pair 0 dw;
    letTensor zvw : C0 := ∑ᵀ over [z,dv,dw,dvw] => z * Expr.pair (-(dv*dw)) dvw;
    yieldTensors [z,zv,zw,zvw]

end AlpogeBuckmaster.Translation.ProfileKey
