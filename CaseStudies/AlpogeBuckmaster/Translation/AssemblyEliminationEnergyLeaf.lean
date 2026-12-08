import Translation.AssemblyElimination
import Translation.AssemblyEliminationHead
import Translation.EnergyLeaf
import Translation.EnergyLeafCellForm

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly CellCalculus Matrix
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {K : Fin D.mesh.count} {B : CellBlocks (CellVars D R K)}
variable {rows : Fin D.mesh.count → ℕ} {dr dz : D.mesh.resolved K → ℕ}
variable {cols total treeWidth nulls count fieldDegree : ℕ}

/-- Construct the elimination residual from the raw cell matrix consumed by the
signed tree and the energy leaf computed from the paper's finite basis tables. -/
def EliminationTables.fromCellTables (W : RowEntry D R T) (e : RangeColumn T K ≃ Fin cols)
    (raw : SignedTree.LeafTables R rows total treeWidth nulls)
    (layout : SignedTree.LeafLayout T rows total treeWidth nulls)
    (basis : EnergyLeaf.BasisTables count)
    (mode : (ι : D.mesh.resolved K) → EnergyLeaf.ModeTables (dr ι) (dz ι))
    (fields : BandFields (CellVars D R K) B.rowCount fieldDegree)
    (rowInverse : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ) : EliminationTables K B where
  degree := fieldDegree
  width := cols
  fields := fields
  range := (rowRangeMatrixWithHead W K (finiteHeadUnit K)).submatrix id e.symm
  cellForm := EnergyLeaf.decodeCellForms R layout.cellRow raw.cell K
  energyLeaf := EnergyLeaf.finiteEnergyLeafForm R K basis mode
  rowInverse := rowInverse

theorem EliminationTables.fromCellTables_linked (W : RowEntry D R T) (e : RangeColumn T K ≃ Fin cols)
    (raw : SignedTree.LeafTables R rows total treeWidth nulls)
    (layout : SignedTree.LeafLayout T rows total treeWidth nulls)
    (basis : EnergyLeaf.BasisTables count)
    (mode : (ι : D.mesh.resolved K) → EnergyLeaf.ModeTables (dr ι) (dz ι))
    (fields : BandFields (CellVars D R K) B.rowCount fieldDegree)
    (rowInverse : Matrix (Fin B.rowCount) (Fin B.rowCount) ℂ)
    (rawMatches : raw.Matches layout)
    (layouts : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (basisMatches : basis.Matches (R.layouts K).bases)
    (coefDeg : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.1).degCoef < count)
    (modeMatches : ∀ ι, (mode ι).Matches R K ι)
    (fieldMatches : fields.Matches (B := B) (D.mesh.box K) (D.mesh.band K))
    (inverse : B.rowFull * rowInverse = 1) :
    (fromCellTables (B := B) W e raw layout basis mode fields rowInverse).Linked (InRowRange W K) := by
  refine linked_onRowRange _ W e ?_ fieldMatches ?_ ?_ ?_
  · have h : finiteHeadUnit (R := R) K = headUnit D R K :=
      funext fun ι => finiteHeadUnit_eq K ι layouts
    simp only [fromCellTables, h, rowRangeMatrix]
    rfl
  · exact congrFun (EnergyLeaf.decodeCellForms_of_treeMatches rawMatches) K
  · exact EnergyLeaf.finiteEnergyLeafForm_eq K basis mode layouts basisMatches coefDeg modeMatches
  · exact inverse

end
end AlpogeBuckmaster.Translation.AssemblyElimination
