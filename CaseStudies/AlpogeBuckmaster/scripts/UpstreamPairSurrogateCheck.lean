import UpstreamFourierCheck
import Translation.PairSurrogateModalReplay

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates
open Breakdown.CertCell Breakdown.CertReduction Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open FourierReference
noncomputable section

set_option maxHeartbeats 1400000 in
/-- The pinned field proofs supply the Fourier data of every compact actuator
projected from this same pairing witness. -/
theorem supportedBudget_checked (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (a : PackedLayout v.cells)
    (w : (reductionCertificate r v a).witness)
    (reps : Finset (ℤ × ℤ)) (O : OffsetExpansionEntry (InstanceData.Reduction.parameters r))
    (same : v.cells.toLayout.mesh w.val = (InstanceData.Reduction.Native.decodedData r v w.val reps O).mesh)
    (pin : Instance.IsPinInstance
      (v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same))
    (cell : CellCalculus.CellCalculusConditions
      (v.cells.withCharges w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)
      (v.cells.decode w.val (InstanceData.Reduction.Native.decodedData r v w.val reps O) same)) :
    let D := InstanceData.Reduction.Native.decodedData r v w.val reps O
    let X := InstanceData.Reduction.paperInstance r (v.data w.val)
    let N := ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val
    RecordBudget v.cells D w.val same X N.globalError :=
  supportedBudget_on_reduction r v a w reps O same witness_exactModes witness_differentiableKeys
    (fun c rs u => (witness_velocitySymmetries c rs u).2) pin cell

/-- info: 'AlpogeBuckmaster.Translation.PairSurrogate.Native.supportedBudget_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportedBudget_checked

set_option maxHeartbeats 1400000 in
/-- Pin the pairing result on the aligned, fully replayed native layer. -/
theorem supportedReplayBudget_checked (r : ReductionLayout n width c e m)
    (v : InstanceData.Reduction.Native.Sources r P) (a : PackedLayout (v.cells.forReduction r v.reduction))
    (w : (reductionCertificate r v a).witness)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (InstanceData.Reduction.parameters r))
    (pin : let l := v.cells.forReduction r v.reduction
      let d := InstanceData.Reduction.Native.replayData r v w.val reps B
      Instance.IsPinInstance (l.withCharges w.val d (replayMesh_eq r v w.val reps B)))
    (cell : let l := v.cells.forReduction r v.reduction
      let d := InstanceData.Reduction.Native.replayData r v w.val reps B
      let same := replayMesh_eq r v w.val reps B
      CellCalculus.CellCalculusConditions (l.withCharges w.val d same) (l.decode w.val d same)) :
    let l := v.cells.forReduction r v.reduction
    let D := InstanceData.Reduction.Native.replayData r v w.val reps B
    let same := replayMesh_eq r v w.val reps B
    let X := InstanceData.Reduction.instanceData r (v.data w.val)
    let N := ReductionNumbers.decode r.base (InstanceData.Reduction.root r (v.data w.val)) a.global w.val
    RecordBudget l D w.val same X N.globalError :=
  supportedBudget_on_replay r v a w reps B (replayMesh_eq r v w.val reps B)
    witness_exactModes witness_differentiableKeys (fun c rs u => (witness_velocitySymmetries c rs u).2) pin cell

/-- info: 'AlpogeBuckmaster.Translation.PairSurrogate.Native.supportedReplayBudget_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supportedReplayBudget_checked

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
