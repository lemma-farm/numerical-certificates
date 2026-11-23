import Translation.InstanceDataReductionNativeReplay
import Translation.CellCalculusRecordReductionPreserve

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

set_option maxHeartbeats 1000000 in
theorem cellMesh (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    (a.cells.forReduction s a.reduction).toLayout.mesh w = (replayData s a w reps B).mesh :=
  a.cells.reductionMesh s a.reduction w reps (decodedData s a w reps B.offset)
    (mesh_count s a w reps B.offset) B

private theorem withCharges_of_eq {rows : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P rows k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (inside : ∀ K, (l.charges w).modeCharges (K.cast (congrArg CellMesh.count same).symm)
      (D.mesh.box K) = D.charges (some K)) : l.withCharges w D same = D := by
  let ch := (l.withCharges w D same).charges
  have h : ch = D.charges := by
    funext K
    cases K with
    | none => rfl
    | some K => exact inside K
  exact congrArg (fun v => { D with charges := v }) h

set_option maxHeartbeats 1000000 in
/-- The cell assembly's charge installation is idempotent when the main
candidate already decodes the same interior corner tables. -/
theorem withCharges_eq (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    let d := replayData s a w reps B
    (a.cells.forReduction s a.reduction).withCharges w d (cellMesh s a w reps B) = d := by
  intro d
  apply withCharges_of_eq
  intro K
  rfl

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
