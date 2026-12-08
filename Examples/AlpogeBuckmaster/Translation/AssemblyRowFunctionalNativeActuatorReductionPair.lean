import Translation.AssemblyRowFunctionalNativeActuatorReduction
import Translation.AssemblyRowFunctionalNativeActuatorPair
import Translation.PairSurrogateReplay

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode AssemblyCellBlocks.Packed
open Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction
open PairSurrogate (Sampler)
noncomputable section

variable (r : Layout n redWidth c e m) (a : Native.Sources r P)
    (pair : PairSurrogate.Native.PackedLayout (a.cells.forReduction r a.reduction))

local notation "pairs" => PairSurrogate.Native.onReduction r a pair
local notation "cells" => a.cells.forReduction r a.reduction
local notation "pairCert" => PairSurrogate.Native.PackedLayout.certificate (pairs) ProfileKey.azimuthOrder

/-- Use the paired enclosure's compact actuator sample on the replayed cell
data with its installed charges. -/
def reductionPairSampler (w : Tensor P) (reps : Finset (ℤ × ℤ))
    (B : ReductionEntries (parameters r))
    (same : (cells).toLayout.mesh w = (Native.replayData r a w reps B).mesh)
    (passed : IncludedAt w (pairCert).premise (pairCert).conclusion)
    (modes : (pairs).ModalFacts w (Native.shape r (a.data w))) :
    Sampler ((cells).withCharges w (Native.replayData r a w reps B) same) :=
  (pairs).sampler _ (Native.shape r (a.data w)) ⟨w, passed⟩ modes
    (PairSurrogate.Native.replay_actuator_eq r a w reps B (Native.shape r (a.data w)))

set_option maxHeartbeats 1800000 in
/-- Project the active and off-row actuator tests against the same sampler
used by the paired enclosure. The passing candidate is common to both. -/
theorem actuatorRows_of_reductionPair {p : CellPlan n}
    (tables : p.Inputs P (cells).rowCount (parameters r))
    (envelopes : PackedRowEnvelopeViews p P (parameters r) degree)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (w : ((PackedActuatorLayout.onReduction r a tables envelopes).certificate ProfileKey.azimuthOrder).witness)
    (same : (cells).toLayout.mesh w.val = (Native.replayData r a w.val reps B).mesh)
    (mesh : IsCellMesh (Native.replayData r a w.val reps B).mesh)
    (passed : IncludedAt w.val (pairCert).premise (pairCert).conclusion)
    (modes : (pairs).ModalFacts w.val (Native.shape r (a.data w.val))) :
    let D := Native.replayData r a w.val reps B
    let Q := (cells).withCharges w.val D same
    let T := tables.blockTables cells w.val D same
    let A := AssemblyCellBlocks.decodeAssembly (p.axes cells w.val D same) T (cellActuatorModel Q)
    RowActuatorChecks A (reductionPairSampler r a pair w.val reps B same passed modes)
      (envelopes.decode cells w.val D same A) w.val := by
  intro D Q T A
  apply actuatorRows_on_reduction r a tables envelopes reps B w same mesh
  intro K i ι u v ε j
  have box : CellLeafQuery.decodeBox (CellReduction.recordWalls cells K) w.val = D.mesh.box K :=
    (CellReduction.recordWalls_eq cells w.val K).trans (meshBox_cast same K)
  rw [← box]
  exact actualSample_of_packed_pair_at pairs Q (Native.shape r (a.data w.val)) ⟨w.val,passed⟩ modes
    (PairSurrogate.Native.replay_actuator_eq r a w.val reps B (Native.shape r (a.data w.val)))
    (CellReduction.recordWalls cells K) i ι u v 0 0 ε j

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
