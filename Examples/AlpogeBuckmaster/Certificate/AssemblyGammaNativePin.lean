import Certificate.AssemblyGammaNativePinAffine
import Certificate.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode
open InstanceDataPins (Coefficients)

/-- Select a single component of the right-hand (pin) profile column. -/
def pinProfileCoefficients (labels k d : ℕ) (label : Fin labels)
    (pin : Fin k) (a b : Fin 3) :
    TensorMap [⟨.complex,[labels,k+k,3,3,d+1,d+1]⟩] [Coefficients d] :=
  tensorMap [f] =>
    letTensor out : Coefficients d := ∑ᵀ (i,j) over [f[l,g,u,v,i,j] as z] =>
      z * Expr.toComplex (δ[l,.integer label.val] * δ[g,.integer (k+pin.val)] *
        δ[u,.integer a.val] * δ[v,.integer b.val]);
    yieldTensors [out]

def pinDifference (d : ℕ) :
    TensorMap [Coefficients d,Coefficients d] [Coefficients d] :=
  tensorMap [f,g] =>
    letTensor out : Coefficients d := ∑ᵀ (i,j) over [f[i,j] as z,g[i,j] as v] => z-v;
    yieldTensors [out]

/-- A static label comparison, represented as a scalar residual. -/
def pinBandFlag (P : TensorTy) (valid : Bool) : TensorMap [P] [R0] :=
  tensorMap [_w] =>
    letTensor out : R0 := ∑ᵀ over [] => if valid then 1 else 0;
    yieldTensors [out]

end AlpogeBuckmaster.Translation.AssemblyGamma
