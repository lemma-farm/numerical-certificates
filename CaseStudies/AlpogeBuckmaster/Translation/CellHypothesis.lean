import Translation.InstanceDataReduction
import Translation.TreeCandidate
import Translation.CreditEvalEnergy

namespace AlpogeBuckmaster.Translation.CellHypothesis
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open CellCalculus
noncomputable section

variable {D : CellLayerData k C nE nM} {X : Instance.InstanceData k C nE nM}
  {N : CoerciveNumbers} {B : ReductionEntries k} {R : CellCalculusEntry D}

/-- The credit matrix of each checked planar patch is the matrix used by the
signed tree. Rectangle coverage and side indices belong to this cell mesh. -/
structure CreditChecks (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s) where
  planar : ∀ j, ∃ dr dz, ∃ tables : CreditPatch.PlanarTables (R.creditPatch j) dr dz,
    tables.decode ((TreeCandidate.leafTables s d).credit j) = R.creditPatch j ∧
      CreditPatch.PlanarChecks tables ((TreeCandidate.leafTables s d).credit j)
  datum : ∀ j r, CreditEval.CreditDatumChecks R j r
  covers : ∀ j, ∃ nr nz, ∃ g : CreditEval.PatchCover D.mesh nr nz, g.Checks (R.creditPatch j)

/-- The original cell hypothesis on the decoded tree. Its reduction,
instance, cell, continuum, and pairing inputs all refer to this same cell layer. -/
theorem of_tree_checks
    (prior : ReductionAdjoint.Checks D X N B) (inst : Instance.IsInstanceEntry D X)
    (mode : Bridge.IsModeClass D.cert.symmetries D.azimuthOrder)
    (cell : CellCalculusConditions D R) (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s)
    (choose : Fin s.nodes → SignedTree.NodeChoice s.width s.columns)
    (tree : TreeCandidate.Checks s d choose) (credit : CreditChecks s d)
    (pair : ∃ ePair : Fin D.mesh.count → ℝ, InstancePair.IsPairSurrogate D R X.actuatorModes ePair ∧
      (∑ K, R.kappaCost K) + ∑ K, ePair K ≤ N.globalError)
    (kappa : ∀ K, 0 ≤ R.kappaCost K) (continuum : ContinuumConditionsGiven D X)
    (bounds : ∃ F : GivenShape.BoundValuesEntry D, GivenShape.IsBoundValuesEntry D F)
    (uniform : IsBoxUniform D) :
    Breakdown.CertCell.CellHypothesis D X R (TreeCandidate.decode s d) N.globalError := by
  have c := prior.base.cell_constants
  have patches := (TreeCandidate.leafTables s d).creditEval_of_planarChecks
    credit.planar credit.datum credit.covers cell.layouts_valid
  exact ⟨inst, cell, TreeCandidate.conditions_of_checks s d choose tree, pair, patches.1, kappa,
    continuum, bounds, prior.base.given_shape, c.rowWeightMax_eq, c.mesh_valid, c.azimuth_ge,
    uniform, c.weightFn_eq, c.coercivity_eq, c.pinWeight_eq, mode⟩

end
end AlpogeBuckmaster.Translation.CellHypothesis
