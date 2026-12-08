import Translation.PairSurrogateReduction
import Translation.InstanceDataReductionNativeReplay
import Translation.CellCalculusRecordReductionPreserve

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
noncomputable section

set_option maxHeartbeats 1500000 in
theorem replay_actuator_eq (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (InstanceData.Reduction.parameters r))
    (F : GivenShapeEntry (InstanceData.Reduction.parameters r))
    (i : Fin (InstanceData.Reduction.parameters r)) :
    let D := InstanceData.Reduction.Native.replayData r v w reps B
    D.cert.actuator i = (ActuatorSupport.withActuators (reductionActuators r v) w D F).cert.actuator i :=
  reduction_actuator_eq r v w reps B.offset F i

private theorem replay_azimuth_eq (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (InstanceData.Reduction.parameters r)) :
    (InstanceData.Reduction.Native.replayData r v w reps B).azimuthOrder = ProfileKey.azimuthOrder := rfl

-- The actuator and azimuth projections above are the only reductions of the
-- physical layer needed by this adapter.
attribute [local irreducible] InstanceData.Reduction.Native.replayData

set_option maxHeartbeats 1000000 in
/-- Replay the pair budget on the final cell record and instance after all
reduction overlays. The same global scalar is read from the passing parent. -/
theorem budget_on_replay (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P)
    (a : PackedLayout (v.cells.forReduction r v.reduction))
    (w : ((onReduction r v a).certificate ProfileKey.azimuthOrder).witness)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (InstanceData.Reduction.parameters r))
    (same : (v.cells.forReduction r v.reduction).toLayout.mesh w.val =
      (InstanceData.Reduction.Native.replayData r v w.val reps B).mesh)
    (modal : (onReduction r v a).ModalFacts w.val
      (InstanceData.Reduction.Native.shape r (v.data w.val)))
    (pin : Instance.IsPinInstance ((v.cells.forReduction r v.reduction).withCharges w.val
      (InstanceData.Reduction.Native.replayData r v w.val reps B) same))
    (cell : CellCalculus.CellCalculusConditions
      ((v.cells.forReduction r v.reduction).withCharges w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same)
      ((v.cells.forReduction r v.reduction).decode w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same))
    (support : SupportChecks
      (D := (v.cells.forReduction r v.reduction).withCharges w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same)
      (InstanceData.Reduction.instanceData r (v.data w.val)).actuatorModes
      ((v.cells.forReduction r v.reduction).decodeWithPins w.val
        (InstanceData.Reduction.Native.replayData r v w.val reps B) same)) :
    RecordBudget (v.cells.forReduction r v.reduction)
      (InstanceData.Reduction.Native.replayData r v w.val reps B) w.val same
      (InstanceData.Reduction.instanceData r (v.data w.val))
      (ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val).globalError := by
  let D := InstanceData.Reduction.Native.replayData r v w.val reps B
  let X := InstanceData.Reduction.instanceData r (v.data w.val)
  let N := ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val
  let p := onReduction r v a
  let F := InstanceData.Reduction.Native.shape r (v.data w.val)
  have source : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators p.actuators w.val D F).cert.actuator i :=
    replay_actuator_eq r v w.val reps B F
  have shared : N.globalError = scalar p.global w.val := rfl
  exact p.budget_with_order D ProfileKey.azimuthOrder w same F modal source X N shared pin
    (replay_azimuth_eq r v w.val reps B) (by decide) cell support

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
