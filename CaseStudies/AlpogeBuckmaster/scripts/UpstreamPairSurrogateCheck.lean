import UpstreamFourierCheck
import Translation.PairSurrogateModalReplay

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates
open Breakdown.CertCell Breakdown.CertReduction Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open FourierReference
noncomputable section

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
