import Translation.CellLeafData
import Translation.AssemblyCellLayerElimination

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.CellCalculus
open AssemblyCellBlocks (CellEnergyTables)
noncomputable section

variable {D : CellLayerData k C nE nM}

def modeField (s : Layout P n) (count : D.mesh.count = n) (K : Fin D.mesh.count)
    (resolved : D.mesh.resolved K = (s.mesh.cells (Fin.cast count K)).resolved)
    (ι : D.mesh.resolved K) : ModeField P :=
  s.field (Fin.cast count K) ⟨ι.val,resolved ▸ ι.property⟩

/-- Elimination and the cell inequality evaluate the identical matrix coefficients. -/
def energyTables (s : Layout P n) (w : Tensor P) (count : D.mesh.count = n) (K : Fin D.mesh.count)
    (resolved : D.mesh.resolved K = (s.mesh.cells (Fin.cast count K)).resolved)
    (basis : EnergyLeaf.BasisTables size) : CellEnergyTables D K where
  basisCount := size
  radialDegree ι := (modeField s count K resolved ι).dr
  heightDegree ι := (modeField s count K resolved ι).dz
  basis := basis
  localMatrix ι := projected (modeField s count K resolved ι).coefficients w

theorem energyTables_match (s : Layout P n) (w : Tensor P) (count : D.mesh.count = n)
    (R : CellCalculusEntry D) (K : Fin D.mesh.count)
    (resolved : D.mesh.resolved K = (s.mesh.cells (Fin.cast count K)).resolved)
    (basis : EnergyLeaf.BasisTables size) (basis_match : basis.Matches (R.layouts K).bases)
    (degrees : ∀ ι : D.mesh.resolved K, ((R.layouts K).layout ι.val).degCoef < size) :
    (energyTables s w count K resolved basis).Matches (withLeaves s w count R) := by
  refine ⟨basis_match, degrees, fun ι p _ => ?_⟩
  exact localMatrix_of_mem s w (Fin.cast count K) ι.val (resolved ▸ ι.property) p

end
end AlpogeBuckmaster.Translation.CellLeaf
