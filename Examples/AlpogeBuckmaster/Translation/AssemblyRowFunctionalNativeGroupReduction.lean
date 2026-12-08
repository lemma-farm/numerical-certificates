import Translation.AssemblyRowFunctionalNativeActuatorReduction

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem Breakdown.CertCell.Assembly
open AssemblyCellBlocks.Packed Breakdown.CellCert.CellAnalysis
open InstanceData.Reduction
open private groupPoly from Translation.AssemblyRowFunctionalNativeGroups
noncomputable section
set_option maxRecDepth 2400

set_option maxHeartbeats 3000000 in
theorem group_on_reduction (r : Layout n redWidth c e m) (a : Native.Sources r P)
    {p : CellPlan n} (tables : p.Inputs P (a.cells.forReduction r a.reduction).rowCount (parameters r))
    (envelopes : PackedRowEnvelopeViews p P (parameters r) degree)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (w : ((PackedActuatorLayout.onReduction r a tables envelopes).certificate ProfileKey.azimuthOrder).witness)
    (same : (a.cells.forReduction r a.reduction).toLayout.mesh w.val = (Native.replayData r a w.val reps B).mesh) :
    let l := a.cells.forReduction r a.reduction
    let D := Native.replayData r a w.val reps B
    let Q := l.withCharges w.val D same
    let R := l.decodeWithPins w.val D same
    let L := p.axes l w.val D same
    let cl : AssemblyCouplingPacked.Layout P L := tables.couplingLayout l w.val D same
    GroupAmplitudeChecks (D := Q) (R := R) (AssemblyCouplingPacked.decode (D := Q) (R := R) (L := L) cl w.val) := by
  intro l D Q R L cl K g curl
  change Fin n at K
  change Fin (tables.couplingCodes K).groups at g
  let h := PackedActuatorLayout.onReduction r a tables envelopes
  have sameBox :
      CellLeafQuery.decodeBox (h.walls K) w.val = D.mesh.box K :=
    (CellReduction.recordWalls_eq l w.val K).trans (meshBox_cast same K)
  refine group_of_projection (D := Q) (R := R) (Q := AssemblyCouplingPacked.decode (D := Q) (R := R) (L := L) cl w.val) K g curl r.model h.model (h.walls K) K
    (AssemblyCouplingPacked.selected (p.cell l.rowCount K) ((tables.couplingCodes K).groupHarmonics g))
    (groupCapView (tables.coupling K) g curl) (h.regions ProfileKey.azimuthOrder) w sameBox rfl
    (groupCapView_at cl w.val K g curl) ?_ ?_
  · intro ι _ j
    change InstanceModel.polynomial r.model (read (a.reduction.pipeMaps (polynomialInput r)) w.val)
      K (if curl then .vorticity else .velocity) ι j.val =
        groupPoly curl (l.withCharges w.val D same) K ι j
    rw [reductionModelData]
    cases curl <;> rfl
  · exact h.group_mem ProfileKey.azimuthOrder K g curl

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
