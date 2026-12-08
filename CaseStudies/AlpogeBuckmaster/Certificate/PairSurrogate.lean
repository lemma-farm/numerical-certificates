import Certificate.FourierReferenceSecant
import Certificate.AssemblyElimination

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates RealNode ComplexNode

/-- Test the undivided modal increment after subtracting the step times the
surrogate column. The final scalar input is the positive rounding slack. -/
def secantResidual : Region (CVec 9) [R0, R0, R0, R0] :=
  FourierReference.secantAmplitudeCheck 9
    (tensorMap [u,b,h,c,ε] => yieldTensors [u,b,h,c,ε])

private def residualArgs :
    TensorMap [CVec 9,CVec 9,R0,R0,R0,R0] [CVec 9,R0,R0,R0,R0] :=
  tensorMap [increment,target,b,h,c,ε] =>
    letTensor u : CVec 9 := ∑ᵀ (j) over [increment[j] as v,target[j] as d,h] =>
      v - Expr.toComplex h * d;
    yieldTensors [u,b,h,c,ε]

/-- Evaluate the modal stencil, subtract the packed target and test the
remainder using the scalar envelope, step, curvature and rounding allowance. -/
def secantRow (v : TensorMap [Q,R0,Vec 3] [CVec 3])
    (point : TensorMap (P :: T) [Q,R0,Vec 3,R0])
    (bound : TensorMap (P :: T) [CVec 9,R0,R0,R0,R0]) : Region P T :=
  FourierReference.secantAmplitudeCheck 9
    (((point.pipeMaps (FourierReference.gradientIncrementMap v)).pairMaps bound).pipeMaps residualArgs)

end AlpogeBuckmaster.Translation.PairSurrogate
