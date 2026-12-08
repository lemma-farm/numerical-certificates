import Certificate.AdjointDefectDensity
import Certificate.DefectFields
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode DefectFields
open private centreTransportStep kineticStep laplacianStep from Certificate.DefectFields

private def transportResult (freq : Slot Γ R0) (z zt drift transpose : Slot Γ V3) :
    Step Γ V3 :=
  ∑ᵀ (i) over [freq,z[i] as v,zt[i] as d,drift[i] as a,transpose[i] as b] =>
    -freq*d-v-a+b

/-- The adjoint transport uses the moved centre and the fixed adjoint at
the same time and point, with the reciprocal centre period. -/
def centreTransport : TensorMap [R0,V3,V3,V3,J3,V3,J3] [V3] :=
  tensorMap [freq,y,z,zt,jz,w,jw] =>
    letTensor drift : V3 := centreTransportStep jz y w;
    letTensor transpose : V3 := kineticStep jw z;
    letTensor out : V3 := transportResult freq z zt drift transpose;
    yieldTensors [out]

def laplacian : TensorMap [H3] [V3] :=
  tensorMap [h] =>
    letTensor out : V3 := laplacianStep h;
    yieldTensors [out]

private def transposeDivergence (h : Slot Γ H3) : Step Γ V3 :=
  ∑ᵀ (i) over [h[j,j,i] as a] => a

/-- The generator contribution differentiates the skew part of its Jacobian. -/
def pinGeneratorDivergence : TensorMap [H3] [V3] :=
  tensorMap [h] =>
    letTensor lap : V3 := laplacianStep h;
    letTensor divT : V3 := transposeDivergence h;
    letTensor out : V3 := ∑ᵀ (i) over [lap[i] as a,divT[i] as b] => a-b;
    yieldTensors [out]

private def addPinDivergence : TensorMap [R0,V3,V3] [V3] :=
  tensorMap [c,g,gs] =>
    letTensor out : V3 := ∑ᵀ (i) over [c,g[i] as a,gs[i] as b] => c*a+b;
    yieldTensors [out]

private def pinDivergenceSum (coef : Fin k → TensorMap Γ [R0])
    (hess : Fin k → TensorMap Γ [H3]) : List (Fin k) → TensorMap Γ [V3]
  | [] => .bind (t := V3) (∑ᵀ (_i) over [] => 0) (.ret (.cons .here .nil))
  | i::is => ((coef i).pairMaps ((hess i).pipeMaps pinGeneratorDivergence)).pairMaps
      (pinDivergenceSum coef hess is) |>.pipeMaps addPinDivergence

def pinDivergence (coef : Fin k → TensorMap Γ [R0]) (hess : Fin k → TensorMap Γ [H3]) : TensorMap Γ [V3] :=
  pinDivergenceSum coef hess (List.finRange k)

/-- Combine the centre transport, pin flux, and all five potential terms in
the exact sign convention of the adjoint defect. -/
def centreRemainder : TensorMap [R0,V3,V3,V3,V3,V3,V3,V3] [V3] :=
  tensorMap [weight,t,lapZ,gen,pressure,lapTheta,lapPhi,flux] =>
    letTensor base : V3 := ∑ᵀ (i) over [t[i] as a,lapZ[i] as b,gen[i] as c] => a-b+c;
    letTensor potential : V3 := ∑ᵀ (i) over [weight,pressure[i] as p,lapTheta[i] as h,lapPhi[i] as g] =>
      p+h+weight*g;
    letTensor out : V3 := ∑ᵀ (i) over [base[i] as a,potential[i] as b,flux[i] as f] => a+b-f;
    yieldTensors [out]

/-- Every term is sampled from the same input binding before assembling the
paper's remainder vector. -/
def centreVector (weight : TensorMap Γ [R0])
    (transport lapZ generators pressure theta phi flux : TensorMap Γ [V3]) : TensorMap Γ [V3] :=
  let sources := (((weight.pairMaps transport).pairMaps lapZ).pairMaps generators).pairMaps
    ((pressure.pairMaps theta).pairMaps (phi.pairMaps flux))
  sources.pipeMaps centreRemainder

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
