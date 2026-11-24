import Translation.InstanceDataReductionNativeCompanionsCharges
import Translation.InstanceDataReductionNativeCompanionsCover
import Translation.AssemblyCellLayerConditions
import Translation.NativeRowConditionsGiven

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell Assembly
open WeightEnclosure.Cumulative (SecantLayout withSecantCertificate sharedPrograms)
noncomputable section

attribute [local irreducible] Region.Mem withNativeCoverChecks
  withFarFieldChecks withChargeChecks

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1600000 in
/-- Assemble the cover and regularity results with the other companion
replays on the identical native record. -/
theorem InputLayout.companionConditions_of_replays
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (f : FarFieldView s a) (k : SecantLayout) (H : CoverReplay c e m)
    (w : (withNativeCoverChecks s a v f).witness)
    (parentPasses :
      (let E := withSecantCertificate s (sharedPrograms s) v.reps k;
        IncludedAt (a.data w.val) E.premise E.conclusion) ∧
      (let B := (v.coverChecks s a).coverCertificate v.reps;
        IncludedAt w.val B.premise B.conclusion))
    (mesh : IsCellMesh (v.inputs s a w.val).D.mesh)
    (potential : AssemblyPotential.EntryReplay (v.inputs s a w.val).Y)
    (pairing : let I := v.inputs s a w.val
      PairingConditions I.D I.R I.Y.assembly I.Y.coupling.pairing (InRowRange I.Y.rows))
    (rows : RowConditionsGiven (v.inputs s a w.val)) :
    AssemblyCellBlocks.CompanionConditions
      (v.inputs s a w.val).Y (v.inputs s a w.val).N.globalError := by
  let far := beforeNativeCoverChecks s a v f w
  let charges := beforeFarFieldChecks s a f far
  have regular := v.entryRegularity_of_chargePass s a w.val (chargePass_of_chargeWitness s a charges) mesh
  have covers := v.covers_of_witness s a f k H w parentPasses mesh
  exact {
    charges := regular.1
    leaves := regular.2
    potential := potential
    pairing := pairing
    offModes := covers.offModes
    exterior := covers.exterior
    exteriorStretch := covers.stretch
    farField := covers.farField
    treeRows := rows.tree_rows
    gaugeKeys := rows.gauge_keys
    realKeys := rows.real_keys
    gaugeTransport := rows.gauge_transport }

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
