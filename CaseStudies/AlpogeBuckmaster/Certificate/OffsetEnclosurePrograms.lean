import Certificate.OffsetEnclosureFields
import Certificate.DefectFields
import Certificate.ReductionStiffOffset

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode DefectFields
open InstantiationCandidate (Layout)
open private dataMap from Certificate.AppendBlock
open private multiplierRow from Certificate.OffsetEnclosurePairs
open private addVectors from Certificate.ProfileTime

abbrev FieldMap (s : Layout n) (out : List TensorTy) := TensorMap (FieldInputs s) out
abbrev SpatialJet (s : Layout n) := FieldMap s [J3,H3]

def shapePrefix (s : Layout n) : TensorMap [ReductionCandidate.Data s] [ShapeCandidate.Data s.base.base] :=
  (adjointInput s).pipeMaps (AdjointCandidate.baseInput s.base)

def frequencyTable (s : Layout n) : TensorMap [ReductionCandidate.Data s] [ShapeValues.Data (shiftLayout s)] :=
  (shapePrefix s).pipeMaps (ShapeCandidate.shapeInput s.base.base)

def frequencyRow (s : Layout n) (i : ℕ) : FieldMap s [R0] :=
  dataMap ((frequencyTable s).pipeMaps (tensorMap [w] =>
    letTensor f : R0 := ShiftEnclosure.readAt w (ShapeValues.shiftWidth (shiftLayout s) + i);
    yieldTensors [f])) (Query s)

def frequencyAt (s : Layout n) : FieldMap s [R0] :=
  let q : FieldMap s [Vec (count s)] := tensorMap [_w,q,_t,_y] => yieldTensors [q]
  ((dataMap (frequencyTable s) (Query s)).pairMaps q).pipeMaps (ShapeValues.frequency (shiftLayout s))

def multiplierAt (s : Layout n) : FieldMap s [Vec (count s)] :=
  let c := AppendBlock.suffixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)
  let q : FieldMap s [Vec (count s)] := tensorMap [_w,q,_t,_y] => yieldTensors [q]
  ((dataMap c (Query s)).pairMaps q).pipeMaps (ReductionStiffOffset.multiplier (count s))

def actuator (s : Layout n) (i : Fin (count s)) : FieldMap s [V3] :=
  let r := RowActuators.supportLayout s.base.base
  let c := r.chart i
  let members := (r.members i).map ProfileField.CompactMember.rep
  let rows := (shapePrefix s).pipeMaps (ShapeCandidate.baseInput s.base.base)
  let point : FieldMap s [Vec c.parameters,R0,V3] := tensorMap [_base,_q,t,y] =>
    letTensor zero : Vec c.parameters := ∑ᵀ (_j) over [] => 0;
    yieldTensors [zero,t,y]
  ((dataMap (rows.pipeMaps (r.field i)) (Query s)).pairMaps point).pipeMaps (ProfileField.evaluate c members)

private def actuatorRows (s : Layout n) : List (Fin (count s)) → FieldMap s [Mat (count s) 3]
  | [] => tensorMap [_base,_q,_t,_y] =>
      letTensor zero : Mat (count s) 3 := ∑ᵀ (_j,_i) over [] => 0;
      yieldTensors [zero]
  | j :: rest => ((actuator s j).pairMaps (actuatorRows s rest)).pipeMaps (tensorMap [f,fs] =>
      letTensor rows : Mat (count s) 3 := ∑ᵀ (l,i) over [f[i] as a, fs[l,i] as b] =>
        δ[l,.integer j.val] * a + b;
      yieldTensors [rows])

def actuators (s : Layout n) : FieldMap s [Mat (count s) 3] := actuatorRows s (List.finRange (count s))

private def centreArgs (s : Layout n) (freq : FieldMap s [R0]) (lam : FieldMap s [Vec (count s)])
    (vel : FieldMap s [V3,V3]) (space : SpatialJet s) (pressure : FieldMap s PressureShape.Result) :
    FieldMap s [R0,Vec (count s),Mat (count s) 3,V3,V3,V3,J3,H3,V3] :=
  let pos : FieldMap s [V3] := tensorMap [_base,_q,_t,y] => yieldTensors [y]
  let a := (freq.pairMaps lam).pairMaps ((actuators s).pairMaps pos)
  let b := (vel.pairMaps space).pairMaps pressure
  (a.pairMaps b).pipeMaps (tensorMap [f,m,acts,y,w,dt,j,h,_p,_pt,gp] =>
    yieldTensors [f,m,acts,y,w,dt,j,h,gp])

/-- Fixed-phase constant coefficient of the adjusted defect. -/
def centreCoefficient (s : Layout n) (spatial : SpatialJet s) : FieldMap s [V3] :=
  (centreArgs s (frequencyRow s 0) (dataMap (multiplierRow s 0) (Query s))
    (centreVelocityJet s) spatial (pressureCoefficientJet s 0)).pipeMaps (DefectFields.centre (count s))

/-- Actual defect with the moving phase, affine frequency and multiplier. -/
def movingDefect (s : Layout n) (spatial : SpatialJet s) : FieldMap s [V3] :=
  (centreArgs s (frequencyAt s) (multiplierAt s) (velocityTimeJet s) spatial (pressureJet s)).pipeMaps
    (DefectFields.centre (count s))

/-- First-order fixed-phase coefficient for one parameter. -/
def linearCoefficient (s : Layout n) (i : Fin (count s)) (base tangent : SpatialJet s) : FieldMap s [V3] :=
  let f := (frequencyRow s 0).pairMaps (frequencyRow s (i.val+1))
  let lam := dataMap (multiplierRow s (count s + i.val*count s)) (Query s)
  let pos : FieldMap s [V3] := tensorMap [_base,_q,_t,y] => yieldTensors [y]
  let a := (f.pairMaps lam).pairMaps ((actuators s).pairMaps pos)
  let values := (centreVelocityJet s).pairMaps (tangentVelocityJet s i)
  let b := (values.pairMaps (base.pairMaps tangent)).pairMaps (pressureCoefficientJet s i.succ)
  (a.pairMaps b).pipeMaps (tensorMap [f,fi,lam,acts,y,w,dt,wi,dti,j,_h,ji,hi,_p,_pt,gp] =>
    yieldTensors [f,fi,lam,acts,y,w,wi,dt,dti,j,ji,hi,gp]) |>.pipeMaps (DefectFields.linear (count s))

def orderedQuadratic (s : Layout n) (i l : Fin (count s)) (first second : SpatialJet s) : FieldMap s [V3] :=
  let fields := (tangentVelocityJet s i).pairMaps (tangentVelocityJet s l)
  let a := (frequencyRow s (i.val+1)).pairMaps (fields.pairMaps (first.pairMaps second))
  a.pipeMaps (tensorMap [fi,wi,_dti,wl,dtl,ji,_hi,jl,_hl] => yieldTensors [fi,wi,wl,dtl,ji,jl])
    |>.pipeMaps DefectFields.quadratic

/-- Keep one term on the diagonal and both orderings off the diagonal. -/
def quadraticCoefficient (s : Layout n) (i l : Fin (count s)) (first second : SpatialJet s) : FieldMap s [V3] :=
  if i = l then orderedQuadratic s i l first second
  else ((orderedQuadratic s i l first second).pairMaps (orderedQuadratic s l i second first)).pipeMaps addVectors

def coefficient (s : Layout n) (base : SpatialJet s) (tangent : Fin (count s) → SpatialJet s) :
    Coefficient (count s) → FieldMap s [V3]
  | .centre => centreCoefficient s base
  | .linear i => linearCoefficient s i base (tangent i)
  | .quadratic i l => quadraticCoefficient s i l (tangent i) (tangent l)

end AlpogeBuckmaster.Translation.OffsetEnclosure
