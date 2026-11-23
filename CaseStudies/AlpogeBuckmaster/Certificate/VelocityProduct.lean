import Auxiliary.FourierReferenceTensor
import Certificate.DefectFields

namespace AlpogeBuckmaster.Translation.VelocityProduct

open NumericalCertificates RealNode ProfileKey
open private sumMaps from Auxiliary.FourierReferenceTensor

abbrev Frame := DefectFields.J3
abbrev PhaseJet := [C0,C0,C0,C0]
abbrev FrameJet := [Frame,Frame,Frame,Frame]
abbrev VectorJet := [C3,C3,C3,C3]

private def applyFrame : TensorMap [Frame,C3] [C3] :=
  tensorMap [F,u] =>
    letTensor out : C3 := ∑ᵀ (i) over [F[i,j] as a,u[j] as b] => Expr.toComplex a * b;
    yieldTensors [out]

private def applyPhase : TensorMap [C0,C3] [C3] :=
  tensorMap [p,u] =>
    letTensor out : C3 := ∑ᵀ (i) over [p,u[i] as a] => p * a;
    yieldTensors [out]

private def frameTerm (f : Slot T Frame) (u : Slot T C3) : TensorMap T [C3] :=
  (TensorMap.ret (.cons f (.cons u .nil))).pipeMaps applyFrame

private def frameProduct : TensorMap (FrameJet ++ VectorJet) VectorJet :=
  let F : Slot (FrameJet ++ VectorJet) Frame := .here
  let Fv : Slot (FrameJet ++ VectorJet) Frame := .next .here
  let Fw : Slot (FrameJet ++ VectorJet) Frame := .next (.next .here)
  let Fvw : Slot (FrameJet ++ VectorJet) Frame := .next (.next (.next .here))
  let u : Slot (FrameJet ++ VectorJet) C3 := .next (.next (.next (.next .here)))
  let uv : Slot (FrameJet ++ VectorJet) C3 := .next (.next (.next (.next (.next .here))))
  let uw : Slot (FrameJet ++ VectorJet) C3 := .next (.next (.next (.next (.next (.next .here)))))
  let uvw : Slot (FrameJet ++ VectorJet) C3 := .next (.next (.next (.next (.next (.next (.next .here))))))
  (frameTerm F u).pairMaps <|
    (sumMaps [frameTerm Fv u, frameTerm F uv]).pairMaps <|
      (sumMaps [frameTerm Fw u, frameTerm F uw]).pairMaps <|
        sumMaps [frameTerm Fvw u, frameTerm Fv uw, frameTerm Fw uv, frameTerm F uvw]

private def phaseTerm (p : Slot T C0) (u : Slot T C3) : TensorMap T [C3] :=
  (TensorMap.ret (.cons p (.cons u .nil))).pipeMaps applyPhase

private def phaseProduct : TensorMap (PhaseJet ++ VectorJet) VectorJet :=
  let p : Slot (PhaseJet ++ VectorJet) C0 := .here
  let pv : Slot (PhaseJet ++ VectorJet) C0 := .next .here
  let pw : Slot (PhaseJet ++ VectorJet) C0 := .next (.next .here)
  let pvw : Slot (PhaseJet ++ VectorJet) C0 := .next (.next (.next .here))
  let u : Slot (PhaseJet ++ VectorJet) C3 := .next (.next (.next (.next .here)))
  let uv : Slot (PhaseJet ++ VectorJet) C3 := .next (.next (.next (.next (.next .here))))
  let uw : Slot (PhaseJet ++ VectorJet) C3 := .next (.next (.next (.next (.next (.next .here)))))
  let uvw : Slot (PhaseJet ++ VectorJet) C3 := .next (.next (.next (.next (.next (.next (.next .here))))))
  (phaseTerm p u).pairMaps <|
    (sumMaps [phaseTerm pv u, phaseTerm p uv]).pairMaps <|
      (sumMaps [phaseTerm pw u, phaseTerm p uw]).pairMaps <|
        sumMaps [phaseTerm pvw u, phaseTerm pv uw, phaseTerm pw uv, phaseTerm p uvw]

/-- Form the four Cartesian jets of the actual phase, frame and reduced-vector
product. The slot order for each factor and result is value, v, w, v then w
in the order `D_v (D_w ·)`. -/
def product : TensorMap (PhaseJet ++ FrameJet ++ VectorJet) VectorJet :=
  let phase : TensorMap (PhaseJet ++ FrameJet ++ VectorJet) PhaseJet :=
    tensorMap [p,pv,pw,pvw,_F,_Fv,_Fw,_Fvw,_u,_uv,_uw,_uvw] => yieldTensors [p,pv,pw,pvw]
  let remaining : TensorMap (PhaseJet ++ FrameJet ++ VectorJet) (FrameJet ++ VectorJet) :=
    tensorMap [_p,_pv,_pw,_pvw,F,Fv,Fw,Fvw,u,uv,uw,uvw] => yieldTensors [F,Fv,Fw,Fvw,u,uv,uw,uvw]
  (phase.pairMaps (remaining.pipeMaps frameProduct)).pipeMaps phaseProduct

end AlpogeBuckmaster.Translation.VelocityProduct
