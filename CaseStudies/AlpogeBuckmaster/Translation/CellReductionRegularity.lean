import Translation.CellCalculusRecordPins
import Translation.CellLeafRegular

namespace AlpogeBuckmaster.Translation.CellCalculusRecord
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus MeasureTheory
noncomputable section

private theorem charges_on_mesh {M : CellMesh} (D : CellLayerData k C e m) (R : CellCalculusEntry D)
    (same : M = D.mesh) (t : EntryChargeData.Tables M.count modes)
    (mesh : IsCellMesh M) (checked : t.Checks M.resolved)
    (mode : ∀ K, D.charges (some K) = t.modeCharges (K.cast (congrArg CellMesh.count same).symm) (D.mesh.box K))
    (entry : ∀ K, R.entryCharges K = t.entryCharges (K.cast (congrArg CellMesh.count same).symm)
      (M.box (K.cast (congrArg CellMesh.count same).symm))) :
    Assembly.EntryChargesRegular D R := by
  subst M
  exact EntryChargeData.entryChargesRegular_of_matches D R t mesh checked mode entry

private theorem Fields.paper_charges {M : CellMesh} (f : Fields k M) (D : CellLayerData k C e m)
    (same : M = D.mesh) (K : Fin D.mesh.count) :
    (f.toPaper D same).entryCharges K = f.entryCharges (K.cast (congrArg CellMesh.count same).symm) := by
  subst M
  rfl

/-- Measurability and boundedness for every integer label and every matrix entry
of the actual cell record, including its closed-boundary pin profile. -/
theorem FiniteLayout.entry_regularity (l : FiniteLayout P s k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (mesh : IsCellMesh D.mesh)
    (checks : (l.charges w).Checks (l.toLayout.mesh w).resolved) :
    let Q := l.withCharges w D same
    let R := l.decodeWithPins w D same
    Assembly.EntryChargesRegular Q R ∧ ∀ K ι a b,
      AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p a b) (volume.restrict (Q.mesh.box K).rect) ∧
      ∃ c : ℝ, ∀ p ∈ (Q.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p a b‖ ≤ c := by
  intro Q R
  let f := l.fields w D same
  constructor
  · exact charges_on_mesh Q R same (l.charges w) (same.symm ▸ mesh) checks (fun _ => rfl)
      (fun K => f.paper_charges Q same K)
  · intro K ι a b
    have leaves := (f.toPaper_at Q same K).2.1
    change AEStronglyMeasurable (fun p => ((f.toPaper Q same).leaves K).localMatrix ι p a b) _ ∧
      ∃ c : ℝ, ∀ p ∈ (Q.mesh.box K).rect, ‖((f.toPaper Q same).leaves K).localMatrix ι p a b‖ ≤ c
    rw [leaves]
    obtain ⟨meas, c, hc⟩ := CellLeaf.regular l.leaf w (K.cast (congrArg CellMesh.count same).symm) ι (Q.mesh.box K)
    exact ⟨(meas a b).aestronglyMeasurable,c,fun p hp => hc p hp a b⟩

end
end AlpogeBuckmaster.Translation.CellCalculusRecord
