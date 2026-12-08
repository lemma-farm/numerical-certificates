import Translation.PairSurrogateSupport
import Translation.InstanceDataReductionNativeReplay
import Translation.CellCalculusRecordReductionPreserve

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates CellCalculusRecord
open Breakdown.CertCell Breakdown.CertReduction Breakdown.CellLayerSystem
open InstanceData.Reduction (Layout parameters)
open InstanceData.Reduction.Native (Sources replayData)
open private actuatorLabels coversBothSigns signed_mem from Translation.PairSurrogateSupport
open private partial_geometry carried_pins from Translation.LinkedPotentials
open private withQuad from Translation.ReductionAdjoint
noncomputable section

private def pinTables (r : Layout n width c e m) (u : Tensor (InstanceData.Reduction.Data r)) :
    Fin (parameters r) → CellMatField n :=
  fun i => PotentialEntry.decodePinCells ((LinkedPotentials.potentialLayout r.base.base).pinCells i)
    (InstanceData.Reduction.potentialData r u)

set_option maxHeartbeats 220000 in
private theorem replay_pinValues (r : Layout n width c e m) (v : Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r)) :
    HEq (replayData r v w reps B).pinValues (pinTables r (v.data w)) := by
  let u := v.data w
  let s := r.base.base
  let g := InstanceData.Reduction.root r u
  let t := ReductionAdjoint.baseData r.base g
  let p := FrozenEnclosureCandidate.potentialData s t
  let raw := InstanceData.Reduction.Native.decodedData r v w reps B.offset
  let count := InstanceData.Reduction.Native.mesh_count r v w reps B.offset
  let a := InstanceData.Reduction.ambient r u raw count
  let d := FrozenEnclosureCandidate.withModel s.base (FrozenEnclosureCandidate.shiftTable s t)
    (ReductionAdjoint.ambientData r.base g a)
  let b := FrozenEnclosureCandidate.withModelNumbers s t (withQuad r.base g B)
  let pins := (LinkedPotentials.potentials s p).pins.pinCells
  simp only [replayData, InstanceData.Reduction.decodedData, ReductionAdjoint.decodedData,
    FrozenEnclosureCandidate.decodedData]
  change HEq (LinkedPotentials.decodedData s p reps d count b).pinValues pins
  exact ((partial_geometry s.base (LinkedPotentials.baseData s p) reps
    (LinkedPotentials.pinAmbient s p d count) count b).2.2.1).trans
    (heq_of_eq (carried_pins count pins))

private theorem pinLabels_of_transport {n d k : ℕ} (count : d = n)
    {a : Fin k → CellMatField d} {b : Fin k → CellMatField n}
    (h : HEq a b) (i : Fin k) (K : Fin d) : (a i).labels K = (b i).labels (K.cast count) := by
  cases count
  cases eq_of_heq h
  rfl

set_option maxHeartbeats 300000 in
private theorem replay_actuatorLabels (r : Layout n width c e m) (u : Tensor (InstanceData.Reduction.Data r)) :
    (InstanceData.Reduction.instanceData r u).actuatorModes = actuatorLabels r := by
  let s := InstanceData.Reduction.rowLayout r
  let g := InstanceData.Reduction.root r u
  let b := ReductionAdjoint.reductionData r.base g
  let w := ReferenceInstantiation.cellData r.base.base.base (ReductionCandidate.reference r.base.base.base b)
  let X := InstanceData.Reduction.paperInstance r u
  simp only [InstanceData.Reduction.instanceData, ReductionAdjoint.instanceData,
    FrozenEnclosureCandidate.instanceData, ReferenceInstantiation.instanceData]
  change (GivenCandidate.instanceData s w X).actuatorModes = _
  exact InstanceData.candidate_actuatorModes s w X (fun i => (r.weights.weights.eps i).modes)
    (fun i => (r.weights.weights.mu i).modes)

theorem replayMesh_eq (r : Layout n width c e m) (v : Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r)) :
    (v.cells.forReduction r v.reduction).toLayout.mesh w = (replayData r v w reps B).mesh :=
  v.cells.reductionMesh r v.reduction w reps
    (InstanceData.Reduction.Native.decodedData r v w reps B.offset)
    (InstanceData.Reduction.Native.mesh_count r v w reps B.offset) B

private theorem supportForRecord {s : RowShift.Layout n} (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    {S A : Fin k → Finset (ℤ × ℤ)} {tables : Fin k → CellMatField n}
    (actuatorEq : S = A) (pinEq : HEq D.pinValues tables)
    (actuators : ∀ i, coversBothSigns (A i) l.pairLabels)
    (pins : ∀ i K, coversBothSigns ((tables i).labels K) l.pairLabels) :
    SupportChecks (D := l.withCharges w D same) S (l.decodeWithPins w D same) := by
  have labels : (l.decodeWithPins w D same).pairLabels = l.pairLabels :=
    (l.decodeWithPins_matches w D same).2.labels.symm
  have layoutCount : (l.toLayout.mesh w).count = n := rfl
  have count : D.mesh.count = n := (congrArg CellMesh.count same).symm.trans layoutCount
  constructor
  · intro i ι hi
    rw [actuatorEq] at hi
    rw [labels]
    exact signed_mem (actuators i) hi
  · intro i K ι hi
    change ι ∈ (D.pinValues i).labels K at hi
    rw [pinLabels_of_transport count pinEq i K] at hi
    rw [labels]
    exact signed_mem (pins i (K.cast count)) hi

attribute [local irreducible] replayData FiniteLayout.decodeWithPins

set_option maxHeartbeats 350000 in
/-- The same signed coverage row supplies the installed catalogs after
replaying the cumulative shape, pin and cell overlays. -/
theorem supportChecks_on_replay (r : Layout n width c e m) (v : Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (same : (v.cells.forReduction r v.reduction).toLayout.mesh w = (replayData r v w reps B).mesh)
    (passes : ReductionSupport r v) :
    let l := v.cells.forReduction r v.reduction
    let D := replayData r v w reps B
    SupportChecks (D := l.withCharges w D same)
      (InstanceData.Reduction.instanceData r (v.data w)).actuatorModes
      (l.decodeWithPins w D same) := by
  intro l D
  exact supportForRecord l w D same (tables := pinTables r (v.data w))
    (replay_actuatorLabels r (v.data w)) (replay_pinValues r v w reps B) passes.1 passes.2

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
