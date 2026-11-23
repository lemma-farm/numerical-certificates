import Translation.KeyParts
import Certificate.MovedSlopeJet
import Certificate.VelocityPhaseHess

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode

abbrev PreparedDirections (s : Layout) := Prepared s ++ [Vec 3,Vec 3]

private def phasePreparedBase (s : Layout) : TensorMap (PreparedDirections s) (Prepared s) :=
  tensorMap [w,t,x,y,r,sq,q,σ,_v,_u] => yieldTensors [w,t,x,y,r,sq,q,σ]

private def phaseGeometryValues (s : Layout) :
    TensorMap (PreparedDirections s) [Vec 3,Vec 3,Vec 3,R0] :=
  tensorMap [_w,_t,_x,y,r,_sq,_q,_σ,v,u] => yieldTensors [y,v,u,r]

private def phaseGeometryData (s : Layout) : TensorMap (PreparedDirections s) [Data s] :=
  .ret (.cons .here .nil)

private def phaseGeometryLength (s : Layout) : TensorMap [Data s] [R0] :=
  tensorMap [w] =>
    letTensor L : R0 := ShiftEnclosure.readAt w 0;
    yieldTensors [L]

private def phasePreparedGeometry (s : Layout) :
    TensorMap (PreparedDirections s) [Vec 3,Vec 3,Vec 3,R0,R0] :=
  (phaseGeometryValues s).pairMaps ((phaseGeometryData s).pipeMaps (phaseGeometryLength s))

private def phasePreparedInputs (s : Layout) (phase : TensorMap (Prepared s) [C0,R0])
    (slopes : TensorMap (Prepared s) [R0,R0,R0]) : TensorMap (PreparedDirections s) PhaseHessInputs :=
  let phase := (phasePreparedBase s).pipeMaps phase
  let slopes := (phasePreparedBase s).pipeMaps slopes
  let select : TensorMap [C0,R0,R0,R0,R0,Vec 3,Vec 3,Vec 3,R0,R0] PhaseHessInputs :=
    tensorMap [z,slope,_slopeAgain,slopeT,_slopeTT,y,v,w,r,L] =>
      yieldTensors [z,slope,slopeT,y,v,w,r,L]
  (phase.pairMaps (slopes.pairMaps (phasePreparedGeometry s))).pipeMaps select

private def phasePreparedJet (s : Layout) (m : ℤ) (phase : TensorMap (Prepared s) [C0,R0])
    (slopes : TensorMap (Prepared s) [R0,R0,R0]) : TensorMap (PreparedDirections s) [C0,C0,C0,C0] :=
  (phasePreparedInputs s phase slopes).pipeMaps (phaseHessProgram m)

/-- Read the phase and its scaled radial slope from the same prepared key data
as the velocity evaluator, and compute its mixed Cartesian jet. -/
def phasePreparedHess (s : Layout) (k : Key) : TensorMap (PreparedDirections s) [C0,C0,C0,C0] :=
  phasePreparedJet s (k.azimuth * (azimuthOrder : ℤ)) (movedPhase s k) (movedSlopeJet s k)

abbrev HessQuery (s : Layout) := [Data s,Vec s.parameters,R0,Vec 3,Vec 3,Vec 3]

private def prepareDirections (s : Layout) : TensorMap (HessQuery s) (PreparedDirections s) :=
  let point : TensorMap (HessQuery s) [Data s,Vec s.parameters,R0,Vec 3] :=
    tensorMap [w,q,σ,y,_v,_u] => yieldTensors [w,q,σ,y]
  let dirs : TensorMap (HessQuery s) [Vec 3,Vec 3] :=
    tensorMap [_w,_q,_σ,_y,v,u] => yieldTensors [v,u]
  (point.pipeMaps (prepare s)).pairMaps dirs

def phasePackedHess (s : Layout) (k : Key) : TensorMap (HessQuery s) [C0,C0,C0,C0] :=
  (prepareDirections s).pipeMaps (phasePreparedHess s k)

end AlpogeBuckmaster.Translation.ProfileKey

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ProfileKey

abbrev MemberHessQuery (c : Chart) (r : Member) :=
  [r.localData c,Vec c.parameters,R0,Vec 3,Vec 3,Vec 3]

private def axisHessPrefix (s : Layout) (d : ℕ) :
    TensorMap [AxisData s d,Vec s.parameters,R0,Vec 3,Vec 3,Vec 3] (HessQuery s) :=
  tensorMap [w,q,σ,y,v,u] =>
    letTensor base : ProfileKey.Data s := ShiftEnclosure.slice w 0;
    yieldTensors [base,q,σ,y,v,u]

/-- Phase jets on the gathered member input used for both velocity branches. -/
def memberPhaseHess (c : Chart) (rep : Member) :
    TensorMap (MemberHessQuery c rep) [C0,C0,C0,C0] :=
  match rep with
  | .nonaxis g k .. => phasePackedHess (layout c g) k
  | .axis g high l j .. =>
    let s := layout c g
    (axisHessPrefix s c.originDegree).pipeMaps (phasePackedHess s ⟨0,l,j,0,high⟩)

end AlpogeBuckmaster.Translation.ProfileField
