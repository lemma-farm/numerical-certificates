import Translation.AssemblyRowFunctionalNativeActuatorSchedule
import Translation.PairSurrogatePackedReduction
import Translation.AssemblyRowFunctionalNativeActuatorReductionData
import Translation.AssemblyRowFunctionalNativeBudgetOperands
import Translation.CellReductionRecord
import Translation.InstanceDataReductionEvalArgs

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CertCell.Assembly
open AssemblyCellBlocks.Packed Breakdown.CellCert.CellAnalysis
open InstanceData.Reduction
open PairSurrogate (Sampler)
open CellPolynomials

noncomputable section

/-- Mount the row checks on the original compact actuator, modal-model and
wall projections from the reduction's common candidate. -/
def PackedActuatorLayout.onReduction (r : Layout n redWidth c e m)
    (a : Native.Sources r P) {p : CellPlan n}
    (tables : p.Inputs P (a.cells.forReduction r a.reduction).rowCount (parameters r))
    (envelopes : PackedRowEnvelopeViews p P (parameters r) degree) :
    PackedActuatorLayout p P (a.cells.forReduction r a.reduction).rowCount (parameters r) degree where
  tables := tables
  envelopes := envelopes
  walls := CellReduction.recordWalls (a.cells.forReduction r a.reduction)
  actual := PairSurrogate.Native.reductionActuators r a
  approximants := a.actuator
  modelLayout := r.model
  model := a.reduction.pipeMaps (polynomialInput r)


theorem meshBox_cast {M N : CellMesh} (same : M = N) (K : Fin M.count) :
    M.box K = N.box (K.cast (congrArg CellMesh.count same)) := by
  subst N
  rfl

theorem reductionActuatorCap (r : Layout n redWidth c e m) (a : Native.Sources r P)
    {p : CellPlan n}
    (tables : p.Inputs P (a.cells.forReduction r a.reduction).rowCount (parameters r))
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (same : (a.cells.forReduction r a.reduction).toLayout.mesh w = (Native.replayData r a w reps B).mesh)
    (K : Fin n) :
    let l := a.cells.forReduction r a.reduction
    let D := Native.replayData r a w reps B
    scalar (actuatorCapView p l.rowCount tables.blocks K) w = (tables.blockTables l w D same K).cellScalars (vecCoord 3) := by
  intro l D
  exact packedCellCost_eval (p.axes l w D same) tables.blocks tables.codes w K 3

set_option maxHeartbeats 2000000 in
/-- Replay the original modal sample program against the actual assembled
rows and the shared polynomial envelope contraction. -/
theorem actuatorRows_on_reduction (r : Layout n redWidth c e m) (a : Native.Sources r P)
    {p : CellPlan n} (tables : p.Inputs P (a.cells.forReduction r a.reduction).rowCount (parameters r))
    (envelopes : PackedRowEnvelopeViews p P (parameters r) degree)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (w : ((PackedActuatorLayout.onReduction r a tables envelopes).certificate ProfileKey.azimuthOrder).witness)
    (same : (a.cells.forReduction r a.reduction).toLayout.mesh w.val = (Native.replayData r a w.val reps B).mesh)
    (mesh : IsCellMesh (Native.replayData r a w.val reps B).mesh)
    (sample : Sampler ((a.cells.forReduction r a.reduction).withCharges w.val (Native.replayData r a w.val reps B) same))
    (sampleAt : ∀ (K : Fin n) i ι u v ε (j : Fin 3),
      vectorAt (actualSample (PairSurrogate.Native.reductionActuators r a)
        (CellReduction.recordWalls (a.cells.forReduction r a.reduction) K) ProfileKey.azimuthOrder i ι)
        (.cons w.val (inputs u v 0 0 ε)) j =
      ((sample.velocity i ι).eval (FourierReference.velocityInputs (sample.data i) 0
        (planePoint (CellLeafQuery.point ((Native.replayData r a w.val reps B).mesh.box K) u v)))).get .here (vecCoord j)) :
    let l := a.cells.forReduction r a.reduction
    let D := Native.replayData r a w.val reps B
    let T := tables.blockTables l w.val D same
    let A := AssemblyCellBlocks.decodeAssembly (p.axes l w.val D same) T
      (cellActuatorModel (l.withCharges w.val D same))
    RowActuatorChecks A sample (envelopes.decode l w.val D same A) w.val := by
  intro l D T A
  let h := PackedActuatorLayout.onReduction r a tables envelopes
  let E := envelopes.decode l w.val D same A
  have sameBox (K : Fin n) :
      CellLeafQuery.decodeBox (h.walls K) w.val = D.mesh.box K :=
    (CellReduction.recordWalls_eq l w.val K).trans (meshBox_cast same K)
  have active (K : Fin n) : (A.blocks K).actuatorRows = h.active K :=
    packed_actuatorLabels (p.axes l w.val D same) tables.codes tables.blocks w.val _ K
  have rowLabel (K : Fin n) (j : Fin (p.rows K)) :
      (A.blocks K).rowLabel j = actuatorRowLabel (tables.codes K) j :=
    packed_actuatorRowLabel (p.axes l w.val D same) tables.codes tables.blocks w.val _ K j
  have diff (K : Fin n) (i : Fin (parameters r)) (ι : ℤ × ℤ) (u v ε : ℝ) (j : Fin 3) :
      vectorAt (actuatorSampleDifference h.actual h.approximants (h.walls K) ProfileKey.azimuthOrder K i ι)
        (.cons w.val (inputs u v 0 0 ε)) j =
      rowActuatorDifference sample K ι i (CellLeafQuery.point (D.mesh.box K) u v) j :=
    actuatorSampleDifference_at h.actual h.approximants (h.walls K) sample K K i ι w.val u v 0 0 ε j
      (sameBox K) (sampleAt K i ι u v ε j)
      (reductionActuatorModelLabels r a w.val reps B K i)
      (reductionActuatorModelCoefficient r a w.val reps B K i ι j)
  refine ⟨?_,?_,?_⟩
  · intro K ι i
    apply point_of_projection (E := E) K ι i (h.walls K)
      (actuatorSampleDifference h.actual h.approximants (h.walls K) ProfileKey.azimuthOrder K i ι.val)
      (h.regions ProfileKey.azimuthOrder) w (sameBox K) (diff K i ι.val)
    exact h.point_mem ProfileKey.azimuthOrder K ι.val i (active K ▸ ι.property)
  · refine weakMargins_of_nonneg fun K => sub_nonneg.mpr ?_
    change Fin n at K
    have valid : IsCellBox (CellLeafQuery.decodeBox (h.walls K) w.val) := by
      rw [sameBox K]
      exact mesh.box_valid K
    have hb := h.budget_sound ProfileKey.azimuthOrder K w valid
    rw [sameBox K] at hb
    change _ ≤ scalar (actuatorCapView p l.rowCount tables.blocks K) w.val at hb
    rw [reductionActuatorCap r a tables w.val reps B same K, ← active K] at hb
    change (∑ ι : (A.blocks K).actuatorRows, ∑ i : Fin (parameters r),
      let E := decodeCellPoly degree (read (envelopes.lookup K ι.val i) w.val)
      (polynomialPairing (D.mesh.box K) E E).re) ≤ (T K).cellScalars (vecCoord 3)
    rw [Finset.univ_eq_attach]
    exact (le_of_eq (Finset.sum_attach _ _)).trans hb
  · intro K j hj i
    apply off_of_projection K ((A.blocks K).rowLabel j) i
      (actuatorSampleDifference h.actual h.approximants (h.walls K) ProfileKey.azimuthOrder K i ((A.blocks K).rowLabel j))
      (h.regions ProfileKey.azimuthOrder) w (diff K i ((A.blocks K).rowLabel j))
    rw [rowLabel K j]
    apply h.off_mem ProfileKey.azimuthOrder K j i
    change actuatorRowLabel (tables.codes K) j ∉ h.active K
    rw [← rowLabel K j, ← active K]
    exact hj

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
