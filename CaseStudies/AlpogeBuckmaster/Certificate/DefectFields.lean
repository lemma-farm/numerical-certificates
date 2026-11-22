import Certificate.RealNode

namespace AlpogeBuckmaster.Translation.DefectFields
open NumericalCertificates RealNode

abbrev V3 := Vec 3
abbrev J3 := Mat 3 3
abbrev H3 : TensorTy := ⟨.real,[3,3,3]⟩

/-- Component convention: G[i,j] is ∂ⱼWᵢ, H[i,j,l] is ∂ⱼ∂ₗWᵢ.
All entries are evaluated at one common (σ,y). -/
def centre (k : Nat) :
    TensorMap [R0,Vec k,Mat k 3,V3,V3,V3,J3,H3,V3] [V3] :=
  tensorMap [freq,lam,act,y,w,dtW,grad,hess,gradPressure] =>
    letTensor transport : V3 :=
      ∑ᵀ (i) over [grad[i,j] as a, y[j] as z, w[j] as v] => a*(z/2+v);
    letTensor kinetic : V3 := ∑ᵀ (i) over [grad[j,i] as a,w[j] as v] => a*v;
    letTensor laplacian : V3 := ∑ᵀ (i) over [hess[i,j,j] as a] => a;
    letTensor force : V3 := ∑ᵀ (i) over [lam[l] as t,act[l,i] as v] => t*v;
    letTensor defect : V3 :=
      ∑ᵀ (i) over [freq[] as t,dtW[i] as d,w[i] as v,transport[i] as a,
        laplacian[i] as h,force[i] as f,gradPressure[i] as p,kinetic[i] as b] =>
        t*d+v/2+a-h+f+p-b;
    yieldTensors [defect]

/-- Linear defect of one parameter tangent, including the gradient of W · Wi. -/
def linear (k : Nat) :
    TensorMap [R0,R0,Vec k,Mat k 3,V3,V3,V3,V3,V3,J3,J3,H3,V3] [V3] :=
  tensorMap [freq,freqI,lam,act,y,w,wi,dtW,dtWi,grad,gradI,hessI,gradPressure] =>
    letTensor transport : V3 :=
      ∑ᵀ (i) over [grad[i,j] as a,gradI[i,j] as b,wi[j] as u,w[j] as v,y[j] as z] =>
        a*u+b*(v+z/2);
    letTensor kinetic : V3 :=
      ∑ᵀ (i) over [grad[j,i] as a,gradI[j,i] as b,wi[j] as u,w[j] as v] => a*u+b*v;
    letTensor laplacian : V3 := ∑ᵀ (i) over [hessI[i,j,j] as a] => a;
    letTensor force : V3 := ∑ᵀ (i) over [lam[l] as t,act[l,i] as v] => t*v;
    letTensor defect : V3 :=
      ∑ᵀ (i) over [freq[] as f,freqI[] as g,dtWi[i] as d,dtW[i] as e,wi[i] as v,
        transport[i] as a,laplacian[i] as h,force[i] as t,gradPressure[i] as p,kinetic[i] as b] =>
        f*d+g*e+v/2+a-h+t+p-b;
    yieldTensors [defect]

/-- Ordered quadratic term. Off-diagonal coefficients add both orders. -/
def quadratic : TensorMap [R0,V3,V3,V3,J3,J3] [V3] :=
  tensorMap [freqI,wi,wl,dtWl,gradI,gradL] =>
    letTensor spatial : V3 :=
      ∑ᵀ (i) over [gradL[i,j] as a,gradI[j,i] as b,gradL[j,i] as c,
        wi[j] as u,wl[j] as v] => a*u-(b*v+c*u)/2;
    letTensor defect : V3 :=
      ∑ᵀ (i) over [freqI[] as f,dtWl[i] as d,spatial[i] as s] => f*d+s;
    yieldTensors [defect]

end AlpogeBuckmaster.Translation.DefectFields
