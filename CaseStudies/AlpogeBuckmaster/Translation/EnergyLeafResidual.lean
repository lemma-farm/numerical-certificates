import Translation.EnergyLeaf
import Translation.EnergyLeafCellForm

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open Breakdown.CertCell CellCalculus
open SignedTree
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- Compute the cell residual from the shared raw tree matrix and the finite energy leaf. -/
theorem finiteCellResidual_eq {T : TreeEntry D R} {rows : Fin D.mesh.count → ℕ}
    {d : LeafTables R rows total width nulls} {e : LeafLayout T rows total width nulls}
    (hCell : d.Matches e) (K : Fin D.mesh.count)
    (basis : BasisTables count) {dr dz : D.mesh.resolved K → ℕ}
    (t : (ι : D.mesh.resolved K) → ModeTables (dr ι) (dz ι))
    (hLayout : IsCellModeLayouts D.azimuthOrder D.mesh K (R.layouts K))
    (hBasis : basis.Matches (R.layouts K).bases)
    (hQ : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.1).degCoef < count)
    (hMode : ∀ ι, (t ι).Matches R K ι) :
    decodeCellForms R e.cellRow d.cell K - finiteEnergyLeafForm R K basis t =
      R.cellForm K - energyLeafForm D R K := by
  rw [decodeCellForms_of_treeMatches hCell, finiteEnergyLeafForm_eq K basis t hLayout hBasis hQ hMode]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
