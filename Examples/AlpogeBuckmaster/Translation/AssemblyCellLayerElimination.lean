import Translation.AssemblyCellLayer
import Translation.AssemblyEliminationEnergyLeaf

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open NumericalCertificates RealNode Matrix
open Breakdown.CertCell CellCalculus Assembly
open AssemblyElimination
open TreeGauge (EntriesVanish productValue productValue_at)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- Only the basis and the local matrices are needed from the energy decoder.
Both Hessian floors come from the same leaves as the budgets. -/
structure CellEnergyTables (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) where
  basisCount : ℕ
  radialDegree : D.mesh.resolved K → ℕ
  heightDegree : D.mesh.resolved K → ℕ
  basis : EnergyLeaf.BasisTables basisCount
  localMatrix : ∀ ι : D.mesh.resolved K,
    Tensor (EnergyLeaf.LocalCoefficients (radialDegree ι) (heightDegree ι))

def CellEnergyTables.mode {K : Fin D.mesh.count} (t : CellEnergyTables D K) (R : CellCalculusEntry D)
    (ι : D.mesh.resolved K) : EnergyLeaf.ModeTables (t.radialDegree ι) (t.heightDegree ι) :=
  ⟨(R.leaves K).hessFloor ι.1, (R.leaves K).curlHessFloor ι.1, t.localMatrix ι⟩

structure CellEnergyTables.Matches {K : Fin D.mesh.count} (t : CellEnergyTables D K)
    (R : CellCalculusEntry D) : Prop where
  basis : t.basis.Matches (R.layouts K).bases
  degree : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.1).degCoef < t.basisCount
  localMatrix : ∀ (ι : D.mesh.resolved K) p, p ∈ (D.mesh.box K).rect →
    (R.leaves K).localMatrix ι.1 p = EnergyLeaf.decodeLocalCoefficients (t.localMatrix ι) p

variable {L : Axes D R} {w : Tables L} {s : Seeds D R T}

def rowInverseResidual (L : Axes D R) (w : Tables L) (K : Fin D.mesh.count) :
    Tensor (ComplexNode.CMat (L.cell K).rows (L.cell K).rows) :=
  fun o => productValue (w K).rowFull (w K).rowInverse o - if (o 0).val = (o 1).val then 1 else 0

def decodeRowInverse (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (K : Fin D.mesh.count) :
    Matrix (Fin ((decodeEntries L w s).assembly.blocks K).rowCount)
      (Fin ((decodeEntries L w s).assembly.blocks K).rowCount) ℂ :=
  fun i j => (w K).rowInverse (pairCoord i j)

theorem rowInverse_of_checks (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (K : Fin D.mesh.count) (h : EntriesVanish (rowInverseResidual L w K)) :
    ((decodeEntries L w s).assembly.blocks K).rowFull * decodeRowInverse L w s K = 1 := by
  ext i j
  let a : Fin (L.cell K).rows := i
  let b : Fin (L.cell K).rows := j
  have hz := h.at a b
  change productValue (w K).rowFull (w K).rowInverse (pairCoord a b) -
    (if a.val = b.val then 1 else 0) = 0 at hz
  rw [productValue_at] at hz
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ l : Fin (L.cell K).rows,
      (w K).rowFull (pairCoord a l) * (w K).rowInverse (pairCoord l b)) =
    (if a = b then 1 else 0)
  simpa only [Fin.ext_iff] using sub_eq_zero.mp hz

variable {treeRows rangeWidth : Fin D.mesh.count → ℕ} {total treeWidth nulls : ℕ}

/-- Use the signed tree's variable enumeration verbatim for each assembly matrix. -/
def axesOfTree (cell : Fin D.mesh.count → CellAxes)
    (tree : SignedTree.LeafLayout T (fun K => (cell K).vars) total treeWidth nulls) : Axes D R :=
  ⟨cell, tree.cellRow⟩

def eliminationTable (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (tree : SignedTree.LeafLayout T treeRows total treeWidth nulls)
    (raw : SignedTree.LeafTables R treeRows total treeWidth nulls)
    (energy : ∀ K, CellEnergyTables D K) (K : Fin D.mesh.count) :
    EliminationTables K ((decodeEntries L w s).assembly.blocks K) :=
  EliminationTables.fromCellTables s.rows (columns K) raw tree (energy K).basis
    ((energy K).mode R) (bandFields L w K) (decodeRowInverse L w s K)

/-- The residual checks consume the signed-tree cell form and the decoded assembly row inverse. -/
structure EliminationChecks (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (tree : SignedTree.LeafLayout T treeRows total treeWidth nulls)
    (raw : SignedTree.LeafTables R treeRows total treeWidth nulls)
    (energy : ∀ K, CellEnergyTables D K) : Prop where
  inverse : ∀ K, EntriesVanish (rowInverseResidual L w K)
  cells : ∀ K, (eliminationTable L w s columns tree raw energy K).Checked

theorem elimination_of_checks
    {columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K)}
    {tree : SignedTree.LeafLayout T treeRows total treeWidth nulls}
    {raw : SignedTree.LeafTables R treeRows total treeWidth nulls}
    {energy : ∀ K, CellEnergyTables D K}
    (mesh : IsCellMesh D.mesh) (cell : CellCalculusConditions D R) (hTree : raw.Matches tree)
    (hEnergy : ∀ K, (energy K).Matches R)
    (h : EliminationChecks L w s columns tree raw energy) :
    EliminationConditions D R (decodeEntries L w s).assembly (InRowRange s.rows) := by
  apply eliminationConditions_of_checks _ _ mesh (eliminationTable L w s columns tree raw energy) _ h.cells
  intro K
  exact EliminationTables.fromCellTables_linked (B := (decodeEntries L w s).assembly.blocks K)
    s.rows (columns K) raw tree
    (energy K).basis ((energy K).mode R) (bandFields L w K)
    (decodeRowInverse L w s K) hTree (cell.layouts_valid K) (hEnergy K).basis
    (hEnergy K).degree (fun ι => ⟨rfl, rfl, (hEnergy K).localMatrix ι⟩)
    (bandFields_matches L w s.actuatorModel K _) (rowInverse_of_checks L w s K (h.inverse K))

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
