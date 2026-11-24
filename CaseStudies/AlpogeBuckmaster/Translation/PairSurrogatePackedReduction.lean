import Translation.InstanceDataReductionNativeData
import Translation.OffsetEnclosureActuators

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode TensorMap
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
noncomputable section

abbrev ReductionLayout := InstanceData.Reduction.Layout

private theorem actuatorTable_eq (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    OffsetEnclosure.actuatorTable s w = LinkedPotentials.rowCandidate s w := by
  rw [OffsetEnclosure.actuatorTable, PotentialEntry.read_pipe, OffsetEnclosure.shapePrefix_read]
  rfl

private def linkedActuatorInput (s : LinkedPotentials.Layout n) :
    TensorMap [LinkedPotentials.Data s] [RowActuators.Data s.base.base.base] :=
  (AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth).pipeMaps
    ((OffsetEnclosure.shapePrefix s.base).pipeMaps (ShapeCandidate.baseInput s.base.base.base))

private theorem linkedActuatorInput_eval (s : LinkedPotentials.Layout n) (w : Tensor (LinkedPotentials.Data s)) :
    PotentialEntry.read (linkedActuatorInput s) w =
      LinkedPotentials.rowCandidate s.base (LinkedPotentials.baseData s w) :=
  (PotentialEntry.read_pipe _ _ _).trans (actuatorTable_eq s.base (LinkedPotentials.baseData s w))

/-- Project the original canonical compact actuators through the same
reduction prefix that installs them in the physical cell layer. -/
def rowFieldInput (r : ReductionLayout n width c e m) :
    TensorMap [InstanceData.Reduction.Data r] [RowActuators.Data (InstanceData.Reduction.rowLayout r)] :=
  (InstanceData.Reduction.potentialInput r).pipeMaps (linkedActuatorInput r.base.base)

theorem rowFieldInput_read (r : ReductionLayout n width c e m) (w : Tensor (InstanceData.Reduction.Data r)) :
    PotentialEntry.read (rowFieldInput r) w =
      LinkedPotentials.rowCandidate r.base.base.base
        (ReductionAdjoint.reductionData r.base (InstanceData.Reduction.root r w)) :=
  (PotentialEntry.read_pipe _ _ _).trans
    (linkedActuatorInput_eval r.base.base (InstanceData.Reduction.potentialData r w))

def reductionActuators (r : ReductionLayout n width c e m)
    (a : InstanceData.Reduction.Native.Sources r P) :
    ActuatorSupport.Layout P n (InstanceData.Reduction.parameters r) :=
  let R := RowActuators.supportLayout (InstanceData.Reduction.rowLayout r)
  let rows := a.reduction.pipeMaps (rowFieldInput r)
  { mesh := R.mesh
    walls := rows.pipeMaps R.walls
    radius := rows.pipeMaps R.radius
    chart := R.chart
    members := R.members
    edge := R.edge
    field := fun i => rows.pipeMaps (R.field i) }

set_option maxHeartbeats 700000 in
private theorem projected_actuator_eq (r : ReductionLayout n width c e m)
    (a : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (D : CellLayerData (InstanceData.Reduction.parameters r) C e m)
    (F : GivenShapeEntry (InstanceData.Reduction.parameters r)) (i : Fin (InstanceData.Reduction.parameters r)) :
    let u := a.data w
    let t := InstanceData.Reduction.rowLayout r
    let v := LinkedPotentials.rowCandidate r.base.base.base
      (ReductionAdjoint.reductionData r.base (InstanceData.Reduction.root r u))
    (ActuatorSupport.withActuators (RowActuators.supportLayout t) v D F).cert.actuator i =
      (ActuatorSupport.withActuators (reductionActuators r a) w D F).cert.actuator i := by
  intro u t v
  have same : PotentialEntry.read ((reductionActuators r a).field i) w =
      PotentialEntry.read ((RowActuators.supportLayout t).field i) v := by
    change PotentialEntry.read ((a.reduction.pipeMaps (rowFieldInput r)).pipeMaps
      ((RowActuators.supportLayout t).field i)) w = _
    simp only [PotentialEntry.read_pipe]
    exact congrArg (fun q => PotentialEntry.read ((RowActuators.supportLayout t).field i) q) (rowFieldInput_read r u)
  let chart := (RowActuators.supportLayout t).chart i
  let members := ((RowActuators.supportLayout t).members i).map ProfileField.CompactMember.rep
  let q := PotentialEntry.read ((RowActuators.supportLayout t).field i) v
  let q' := PotentialEntry.read ((reductionActuators r a).field i) w
  change shapeInfoField (ProfileField.shapeParams chart members q) (ProfileField.givenJets chart members q).model =
    shapeInfoField (ProfileField.shapeParams chart members q') (ProfileField.givenJets chart members q').model
  rw [show q' = q from same]

theorem reduction_actuator_model_eq (r : ReductionLayout n width c e m)
    (a : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (D : CellLayerData (InstanceData.Reduction.parameters r) C e m)
    (F : GivenShapeEntry (InstanceData.Reduction.parameters r)) (i : Fin (InstanceData.Reduction.parameters r)) :
    OffsetEnclosure.actuatorModel r.base.base.base
      (ReductionAdjoint.reductionData r.base (InstanceData.Reduction.root r (a.data w))) i =
      (ActuatorSupport.withActuators (reductionActuators r a) w D F).cert.actuator i := by
  have eq := OffsetEnclosure.actuatorModel_eq r.base.base.base
    (ReductionAdjoint.reductionData r.base (InstanceData.Reduction.root r (a.data w))) D F
  rw [actuatorTable_eq] at eq
  exact (congrFun eq i).trans (projected_actuator_eq r a w D F i)

set_option maxHeartbeats 700000 in
theorem reduction_actuator_eq (r : ReductionLayout n width c e m)
    (a : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (InstanceData.Reduction.parameters r)) (F : GivenShapeEntry _)
    (i : Fin (InstanceData.Reduction.parameters r)) :
    let D := InstanceData.Reduction.Native.decodedData r a w reps O
    D.cert.actuator i = (ActuatorSupport.withActuators (reductionActuators r a) w D F).cert.actuator i :=
  projected_actuator_eq r a w (InstanceData.Reduction.Native.decodedData r a w reps O) F i

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
