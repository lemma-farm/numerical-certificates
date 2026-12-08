import Certificate.OffsetEnclosureDefect
import Certificate.ProfileTime
import Certificate.PressureTensorShift

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode ProfileField
open InstantiationCandidate (Layout)
open private FieldSpec.payload from Certificate.ProfileField
open private dataMap from Certificate.AppendBlock

abbrev Family (s : Layout n) :=
  FamilyData (shiftLayout s).chart (shiftLayout s).centre (shiftLayout s).tangents

def familyInput (s : Layout n) : TensorMap [ReductionCandidate.Data s] [Family s] :=
  (shiftInput s).pipeMaps <| tensorMap [w] =>
    letTensor family : Family s := ShiftEnclosure.slice w scalarWidth;
    yieldTensors [family]

def pressureBlock (s : Layout n) : TensorMap [ReductionCandidate.Data s] [PressureShape.Data s.pressure] :=
  (instantiationInput s).pipeMaps (AppendBlock.suffixMap (InstantiationCandidate.width s)
    (InstantiationCandidate.pressureWidth s))

abbrev Query (s : Layout n) := [Vec (count s),R0,Vec 3]

def velocityInputs (s : Layout n) : TensorMap (FieldInputs s) (Family s :: Query s) :=
  (dataMap (familyInput s) (Query s)).pairMaps <| tensorMap [_base,q,t,y] => yieldTensors [q,t,y]

def pressureInputs (s : Layout n) : TensorMap (FieldInputs s) (ShiftEnclosure.Data (shiftLayout s) :: PressureShape.Data s.pressure :: Query s) :=
  ((dataMap (shiftInput s) (Query s)).pairMaps (dataMap (pressureBlock s) (Query s))).pairMaps <|
    tensorMap [_base,q,t,y] => yieldTensors [q,t,y]

/-- The complete moving pressure, its time derivative and its unadjusted
gradient, read from the reduction candidate's pressure and velocity header. -/
def pressureJet (s : Layout n) : TensorMap (FieldInputs s) PressureShape.Result :=
  (pressureInputs s).pipeMaps (PressureShape.evaluateShiftPressure (shiftLayout s) s.pressure)

private def zeroPressureParameter (s : Layout n) :
    TensorMap (ShiftEnclosure.Data (shiftLayout s) :: PressureShape.Data s.pressure :: Query s)
      (ShiftEnclosure.Data (shiftLayout s) :: PressureShape.Data s.pressure :: Query s) :=
  tensorMap [w,p,_q,t,y] =>
    letTensor zero : Vec (count s) := ∑ᵀ (i) over [] => 0;
    yieldTensors [w,p,zero,t,y]

/-- Fixed-phase pressure for the selected centre (index zero) or tangent
(index i+1). The radial phase and chart still come from the shared header. -/
def pressureCoefficientJet (s : Layout n) (i : Fin (count s+1)) :
    TensorMap (FieldInputs s) PressureShape.Result :=
  (pressureInputs s).pipeMaps <|
    (zeroPressureParameter s).pipeMaps (PressureShape.evaluateShiftPressureField (shiftLayout s) s.pressure i)

/-- Velocity and its time derivative with the same moving phase and weights. -/
def velocityTimeJet (s : Layout n) : TensorMap (FieldInputs s) [Vec 3,Vec 3] :=
  let layout := shiftLayout s
  (velocityInputs s).pipeMaps <|
    (ProfileField.affine layout.chart layout.centre layout.tangents layout.arity).pairMaps
      (ProfileTime.affine layout.chart layout.centre layout.tangents layout.arity)

private def velocityCoefficientData (s : Layout n) (f : FieldSpec) (offset : ℕ) :
    TensorMap (Family s :: Query s) [ProfileField.Data (f.chart (shiftLayout s).chart) f.members,
      Vec (count s), R0, Vec 3] :=
  tensorMap [w,_q,t,y] =>
    letTensor part : ProfileField.Data (f.chart (shiftLayout s).chart) f.members :=
      ProfileField.extract (shiftLayout s).chart f offset w;
    letTensor zero : Vec (count s) := ∑ᵀ (i) over [] => 0;
    yieldTensors [part,zero,t,y]

private def velocityPart (s : Layout n) (f : FieldSpec) (off : ℕ) : TensorMap (FieldInputs s) [Vec 3,Vec 3] :=
  let c := f.chart (shiftLayout s).chart
  (velocityInputs s).pipeMaps <| (velocityCoefficientData s f off).pipeMaps <|
    (ProfileField.evaluate c f.members).pairMaps (ProfileTime.evaluate c f.members)

/-- Fixed-phase velocity and time derivative for the centre. -/
def centreVelocityJet (s : Layout n) : TensorMap (FieldInputs s) [Vec 3,Vec 3] :=
  velocityPart s (shiftLayout s).centre (header (shiftLayout s).chart)

/-- Fixed-phase velocity and time derivative for one tangent. -/
def tangentVelocityJet (s : Layout n) (i : Fin (count s)) : TensorMap (FieldInputs s) [Vec 3,Vec 3] :=
  let layout := shiftLayout s
  let j := i.cast layout.arity.symm
  velocityPart s (layout.tangents.get j)
    (header layout.chart + FieldSpec.payload layout.centre + ((layout.tangents.take j.val).map FieldSpec.payload).sum)

end AlpogeBuckmaster.Translation.OffsetEnclosure
