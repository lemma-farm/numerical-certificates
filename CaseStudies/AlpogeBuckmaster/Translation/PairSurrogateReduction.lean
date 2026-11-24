import Translation.PairSurrogatePacked
import Translation.PairSurrogatePackedReduction
import Translation.ReductionNumbers

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode
open Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
noncomputable section

abbrev onReduction (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P)
    {l : CellCalculusRecord.FiniteLayout P (InstanceData.Reduction.rowLayout r).rowShift
      (InstanceData.Reduction.parameters r)} (a : PackedLayout l) : PackedLayout l :=
  { a with actuators := reductionActuators r v }

private theorem reduction_azimuth_eq (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (InstanceData.Reduction.parameters r)) :
    (InstanceData.Reduction.Native.decodedData r v w reps O).azimuthOrder = ProfileKey.azimuthOrder := rfl

-- The actuator and azimuth projections above are the only reductions of the
-- physical layer needed by this adapter.
attribute [local irreducible] InstanceData.Reduction.Native.decodedData

set_option maxHeartbeats 1000000 in
/-- On the native reduction record, the Fourier stencil, cell and global
error scalars all decode from this same candidate. -/
theorem budget_on_reduction (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (a : PackedLayout v.cells)
    (w : ((onReduction r v a).certificate ProfileKey.azimuthOrder).witness)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (InstanceData.Reduction.parameters r))
    (same : v.cells.toLayout.mesh w.val =
      (InstanceData.Reduction.Native.decodedData r v w.val reps O).mesh)
    (modal : (onReduction r v a).ModalFacts w.val
      (InstanceData.Reduction.Native.shape r (v.data w.val)))
    (pin : Instance.IsPinInstance
      (v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same))
    (cell : CellCalculus.CellCalculusConditions
      (v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)
      (v.cells.decode w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same))
    (support : SupportChecks
      (D := v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)
      (InstanceData.Reduction.paperInstance r (v.data w.val)).actuatorModes
      (v.cells.decodeWithPins w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)) :
    RecordBudget v.cells (InstanceData.Reduction.Native.decodedData r v w.val reps O) w.val same
      (InstanceData.Reduction.paperInstance r (v.data w.val))
      (ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val).globalError := by
  let D := InstanceData.Reduction.Native.decodedData r v w.val reps O
  let X := InstanceData.Reduction.paperInstance r (v.data w.val)
  let N := ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val
  let p := onReduction r v a
  let F := InstanceData.Reduction.Native.shape r (v.data w.val)
  have source : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators p.actuators w.val D F).cert.actuator i :=
    reduction_actuator_eq r v w.val reps O F
  have shared : N.globalError = scalar p.global w.val := rfl
  exact p.budget_with_order D ProfileKey.azimuthOrder w same F modal source X N shared pin
    (reduction_azimuth_eq r v w.val reps O) (by decide) cell support

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
