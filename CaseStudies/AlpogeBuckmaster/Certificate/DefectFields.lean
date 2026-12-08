import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.DefectFields
open NumericalCertificates RealNode

abbrev V3 := Vec 3
abbrev J3 := Mat 3 3
abbrev H3 : TensorTy := ⟨.real,[3,3,3]⟩

private def centreTransportStep (grad : Slot Γ J3) (y w : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [grad[i,j] as a, y[j] as z, w[j] as v] => a*(z/2+v)

private def kineticStep (grad : Slot Γ J3) (w : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [grad[j,i] as a,w[j] as v] => a*v

private def laplacianStep (hess : Slot Γ H3) : Step Γ V3 :=
  ∑ᵀ (i) over [hess[i,j,j] as a] => a

private def forceStep (lam : Slot Γ (Vec k)) (act : Slot Γ (Mat k 3)) : Step Γ V3 :=
  ∑ᵀ (i) over [lam[l] as t,act[l,i] as v] => t*v

private def centreResultStep (freq : Slot Γ R0) (dtW w transport laplacian force gradPressure kinetic :
    Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [freq,dtW[i] as d,w[i] as v,transport[i] as a,
    laplacian[i] as h,force[i] as f,gradPressure[i] as p,kinetic[i] as b] =>
    freq*d+v/2+a-h+f+p-b

/-- Component convention: G[i,j] is ∂ⱼWᵢ, H[i,j,l] is ∂ⱼ∂ₗWᵢ.
All entries are evaluated at one common (σ,y). -/
def centre (k : Nat) :
    TensorMap [R0,Vec k,Mat k 3,V3,V3,V3,J3,H3,V3] [V3] :=
  tensorMap [freq,lam,act,y,w,dtW,grad,hess,gradPressure] =>
    letTensor transport : V3 := centreTransportStep grad y w;
    letTensor kinetic : V3 := kineticStep grad w;
    letTensor laplacian : V3 := laplacianStep hess;
    letTensor force : V3 := forceStep lam act;
    letTensor defect : V3 := centreResultStep freq dtW w transport laplacian force gradPressure kinetic;
    yieldTensors [defect]

private def linearTransportStep (grad gradI : Slot Γ J3) (wi w y : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [grad[i,j] as a,gradI[i,j] as b,wi[j] as u,w[j] as v,y[j] as z] =>
    a*u+b*(v+z/2)

private def linearKineticStep (grad gradI : Slot Γ J3) (wi w : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [grad[j,i] as a,gradI[j,i] as b,wi[j] as u,w[j] as v] => a*u+b*v

private def linearResultStep (freq freqI : Slot Γ R0) (dtWi dtW wi transport laplacian force
    gradPressure kinetic : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [freq,freqI,dtWi[i] as d,dtW[i] as e,wi[i] as v,
    transport[i] as a,laplacian[i] as h,force[i] as t,gradPressure[i] as p,kinetic[i] as b] =>
    freq*d+freqI*e+v/2+a-h+t+p-b

/-- Linear defect of one parameter tangent, including the gradient of W · Wi. -/
def linear (k : Nat) :
    TensorMap [R0,R0,Vec k,Mat k 3,V3,V3,V3,V3,V3,J3,J3,H3,V3] [V3] :=
  tensorMap [freq,freqI,lam,act,y,w,wi,dtW,dtWi,grad,gradI,hessI,gradPressure] =>
    letTensor transport : V3 := linearTransportStep grad gradI wi w y;
    letTensor kinetic : V3 := linearKineticStep grad gradI wi w;
    letTensor laplacian : V3 := laplacianStep hessI;
    letTensor force : V3 := forceStep lam act;
    letTensor defect : V3 := linearResultStep freq freqI dtWi dtW wi transport laplacian force gradPressure kinetic;
    yieldTensors [defect]

private def quadraticSpatialStep (gradI gradL : Slot Γ J3) (wi wl : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [gradL[i,j] as a,gradI[j,i] as b,gradL[j,i] as c,
    wi[j] as u,wl[j] as v] => a*u-(b*v+c*u)/2

private def quadraticResultStep (freqI : Slot Γ R0) (dtWl spatial : Slot Γ V3) : Step Γ V3 :=
  ∑ᵀ (i) over [freqI,dtWl[i] as d,spatial[i] as s] => freqI*d+s

/-- Ordered quadratic term. Off-diagonal coefficients add both orders. -/
def quadratic : TensorMap [R0,V3,V3,V3,J3,J3] [V3] :=
  tensorMap [freqI,wi,wl,dtWl,gradI,gradL] =>
    letTensor spatial : V3 := quadraticSpatialStep gradI gradL wi wl;
    letTensor defect : V3 := quadraticResultStep freqI dtWl spatial;
    yieldTensors [defect]

end AlpogeBuckmaster.Translation.DefectFields
