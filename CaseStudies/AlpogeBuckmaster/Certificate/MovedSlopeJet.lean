import Batteries.Tactic.OpenPrivate
import Certificate.ProfileKey
import Certificate.JetSelected

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode

private def selectedJet (c : Slot Γ (Mat (n+2) (d+1))) (k : Slot Γ (Vec (n+3)))
    (t : Slot Γ R0) (o : ℕ) : Step Γ R0 :=
  ∑ᵀ over [c[i,p] as a,k[j] as lo,k[h] as hi,t] =>
    δ[j,i] * δ[h,i+1] * JetSpline.nonnegativeSide (t-lo) *
      (1-JetSpline.nonnegativeSide (t-hi)) * a * jet o p t

private def chartJetOrder (n d o : ℕ) : TensorMap [Data n d,R0] [R0] :=
  tensorMap [w,t] =>
    letTensor k : Vec (n+3) := knotsSlot (n:=n) (d:=d) w;
    letTensor c : Mat (n+2) (d+1) := coeffSlot (n:=n) (d:=d) w;
    letTensor out : R0 := selectedJet c k t o;
    yieldTensors [out]

/-- The value and first two chart derivatives of the selected step polynomial. -/
def chartJetMap (n d : ℕ) : TensorMap [Data n d,R0] [R0,R0,R0] :=
  (chartJetOrder n d 0).pairMaps ((chartJetOrder n d 1).pairMaps (chartJetOrder n d 2))

end AlpogeBuckmaster.Translation.StepPhase

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode
open private slice entry stepSize rates from Certificate.ProfileKey

private def stepJetInputs (s : Layout) : TensorMap (Prepared s) [StepPhase.Data s.stepCells s.stepDegree,R0] :=
  tensorMap [w,t,_x,_y,_r,_sq,_q,_σ] =>
    letTensor step : StepPhase.Data s.stepCells s.stepDegree := slice w 0;
    yieldTensors [step,t]

private def slopeJetHeader (s : Layout) : TensorMap (Prepared s) [R0,R0,R0,R0] :=
  tensorMap [w,t,_x,_y,_r,_sq,_q,_σ] =>
    letTensor L : R0 := entry w 0;
    letTensor A : R0 := entry w (stepSize s);
    letTensor B : R0 := entry w (stepSize s+1);
    yieldTensors [L,A,B,t]

private def slopeJetRate (s : Layout) : TensorMap (Prepared s) [R0] :=
  tensorMap [w,_t,_x,_y,_r,_sq,q,_σ] =>
    letTensor rate : Vec s.parameters := slice w (rates s);
    letTensor drift : R0 := ∑ᵀ over [rate[i] as a,q[i] as b] => a*b;
    yieldTensors [drift]

private def slopeJetInputs (s : Layout) : TensorMap (Prepared s) [R0,R0,R0,R0,R0] :=
  (slopeJetHeader s).pairMaps (slopeJetRate s)

private def slopeJetCombine (j : ℤ) : TensorMap [R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0] :=
  tensorMap [L,A,B,t,drift,s₀,s₁,s₂] =>
    letTensor slope : R0 := ∑ᵀ over [L,A,B,t,drift,s₀] =>
      let r := L*t/(1-t)
      Expr.toReal (.integer j) * (2*A*r^2/(B+r^2) + drift*s₀);
    letTensor dt : R0 := ∑ᵀ over [L,A,B,t,drift,s₁] =>
      let r := L*t/(1-t)
      let r₁ := L/(1-t)^2
      let v := 2*r*r₁
      Expr.toReal (.integer j) * (2*A*B*v/(B+r^2)^2 + drift*s₁);
    letTensor dtt : R0 := ∑ᵀ over [L,A,B,t,drift,s₂] =>
      let r := L*t/(1-t)
      let r₁ := L/(1-t)^2
      let r₂ := 2*L/(1-t)^3
      let d := B+r^2
      let v := 2*r*r₁
      let a := 2*r₁^2+2*r*r₂
      Expr.toReal (.integer j) * (2*A*B*(a/d^2 - 2*v^2/d^3) + drift*s₂);
    yieldTensors [slope,dt,dtt]

/-- The scaled moving-phase slope and its first two derivatives in compact radius. -/
def movedSlopeJet (s : Layout) (key : Key) : TensorMap (Prepared s) [R0,R0,R0] :=
  ((slopeJetInputs s).pairMaps ((stepJetInputs s).pipeMaps (StepPhase.chartJetMap s.stepCells s.stepDegree)))
    |>.pipeMaps (slopeJetCombine key.phaseIndex)

end AlpogeBuckmaster.Translation.ProfileKey
