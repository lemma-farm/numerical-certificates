import Translation.InstanceDataReductionNativeInputs
import Translation.CellReductionTreeCredit
import Translation.CellHypothesis
import Translation.EnclosureChecks

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open CellCalculus
noncomputable section
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000
attribute [local irreducible] CellReduction.withTreeCredit CellReduction.join Region.Mem replayData entries

/-- Combine the checked tree and credit program with the cell, pair and
continuum consequences on the complete native tuple. -/
theorem InputLayout.cell_of_tree_credit (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a)
    (credit : CellReductionCredit.StaticProgram (a.cells.forReduction s a.reduction) t g)
    (base : Certificate P tests)
    (w : (CellReduction.withTreeCredit v.tree v.treeInput credit base).witness) :
    let I := v.inputs s a w.val
    WeightEnclosure.Cumulative.EnclosureChecks I.D I.X I.N I.B →
    I.D.azimuthOrder = (rowLayout s).rowShift.rows.azimuthOrder →
    CellCalculusConditions I.D I.R →
    (∃ ePair : Fin I.D.mesh.count → ℝ, InstancePair.IsPairSurrogate I.D I.R I.X.actuatorModes ePair ∧
      (∑ K, I.R.kappaCost K) + ∑ K, ePair K ≤ I.N.globalError) →
    (∀ K, 0 ≤ I.R.kappaCost K) →
    ContinuumConditionsGiven I.D I.X →
    (∃ F : GivenShape.BoundValuesEntry I.D, GivenShape.IsBoundValuesEntry I.D F) →
    IsBoxUniform I.D →
    Breakdown.CertCell.CellHypothesis I.D I.X I.R I.T I.N.globalError := by
  intro I prior order calculus pair kappa continuum bounds uniform
  let B := entries s a v.shells v.offset w.val
  let D := replayData s a w.val v.reps B
  let l := a.cells.forReduction s a.reduction
  let same := cellMesh s a w.val v.reps B
  let keys := v.keys.values l w.val v.tree D same
  let tree := v.tree.realize w.val D same keys
  let codes := v.tree.codes w.val D same keys
  let raw := TreeCandidate.Packed.tables tree codes (CellCalculusRecord.project v.treeInput w.val)
  have mesh : IsCellMesh D.mesh := prior.reduction.base.cell_constants.mesh_valid
  have joined := CellReduction.treeCredit_of_witness v.tree v.treeInput credit base w D same order
    mesh keys
  obtain ⟨treeProof, ⟨creditProof⟩⟩ := joined
  exact AlpogeBuckmaster.Translation.CellHypothesis.of_tree_conditions
    (D := I.D) (X := I.X) (N := I.N) (B := I.B) (R := I.R)
    prior.reduction prior.instance_entry prior.mode_class calculus tree raw treeProof creditProof
    pair kappa continuum bounds uniform

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
