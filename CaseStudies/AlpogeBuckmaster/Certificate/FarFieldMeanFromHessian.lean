import Certificate.FarFieldVort
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FarFieldVort

open NumericalCertificates ComplexNode
open private alt from Certificate.FarFieldVort

abbrev HessianMode : TensorTy := ⟨.complex, [3, 3, 3]⟩

private def curlModeStep (H : Slot Γ HessianMode) : Step Γ (CMat 3 3) :=
  ∑ᵀ (i,b) over [H[m,b,j] as z] => Expr.toComplex (alt i j m) * z

/-- Contract an actual Fourier Hessian coefficient in its curl direction. -/
def curlMode : TensorMap [HessianMode] [CMat 3 3] :=
  tensorMap [H] =>
    letTensor M : CMat 3 3 := curlModeStep H;
    yieldTensors [M]

end AlpogeBuckmaster.Translation.FarFieldVort
