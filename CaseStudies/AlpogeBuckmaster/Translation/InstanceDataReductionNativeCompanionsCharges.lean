import Translation.InstanceDataReductionNativeCompanionsChargeProgram
import Translation.InstanceDataReductionNativeInputsChecks

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell CellCalculus Assembly MeasureTheory
noncomputable section

/-- Regularity of the charges and local leaf matrices used in the companion clauses. -/
def EntryRegularity (D : CellLayerData k C e m) (R : CellCalculusEntry D) : Prop :=
  EntryChargesRegular D R ∧ ∀ K ι i j,
    AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p i j)
      (volume.restrict (D.mesh.box K).rect) ∧
    ∃ bound : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p i j‖ ≤ bound

private theorem finiteEntryRegularity {shift : RowShift.Layout n}
    (l : CellCalculusRecord.FiniteLayout P shift k) (w : Tensor P)
    (pass : IncludedAt w l.chargeCertificate.premise l.chargeCertificate.conclusion)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (mesh : IsCellMesh D.mesh) :
    EntryRegularity (l.withCharges w D same) (l.decodeWithPins w D same) :=
  l.entry_regularity_of_charge_pass w pass D same mesh

attribute [local irreducible] EntryRegularity Region.Mem Reduction.certificate

set_option maxRecDepth 2400 in
set_option maxHeartbeats 700000 in
/-- The finite corner and mode rows act on the exact dependent tuple. -/
theorem InputLayout.entryRegularity_of_chargePass
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a) (w : Tensor P)
    (pass : let l := a.cells.forReduction s a.reduction
      IncludedAt w l.chargeCertificate.premise l.chargeCertificate.conclusion)
    (mesh : IsCellMesh (v.inputs s a w).D.mesh) :
    EntryRegularity (v.inputs s a w).D (v.inputs s a w).R := by
  simp only [InputLayout.inputs] at mesh ⊢
  let B := entries s a v.shells v.offset w
  let D := replayData s a w v.reps B
  let l := a.cells.forReduction s a.reduction
  let same := cellMesh s a w v.reps B
  have result := finiteEntryRegularity l w pass D same mesh
  exact result

set_option maxHeartbeats 750000 in
/-- Recover charge and leaf regularity using the mesh proof from the reduction prefix. -/
theorem InputLayout.entryRegularity_of_chargeWitness
    (regularity : ∀ J : GivenShape.GivenJetData, GivenShape.IsGivenJetData J →
      GivenShape.IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val)
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (w : (withChargeChecks s a).witness) :
    EntryRegularity (v.inputs s a w.val).D (v.inputs s a w.val).R := by
  have prior := InputLayout.reduction_of_pass regularity agree s a v w.val (reductionPass_of_chargeWitness s a w)
  exact InputLayout.entryRegularity_of_chargePass s a v w.val (chargePass_of_chargeWitness s a w)
    prior.2.1.rows.values.mesh_valid

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
