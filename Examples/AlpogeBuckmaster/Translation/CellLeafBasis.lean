import Translation.CellBasis
import Translation.CellLeafEnergy

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.Reduction
noncomputable section

/-- Both the basis and the local matrix supplied to elimination are tied to
the original leaf. The raw checks use the exact physical endpoints. -/
theorem energyTables_match_of_basis_checks {D : CellLayerData k C nE nM}
    (s : Layout P n) (w : Tensor P) (count : D.mesh.count = n) (R : CellCalculusEntry D)
    (K : Fin D.mesh.count) (hbox : IsCellBox (D.mesh.box K))
    (resolved : D.mesh.resolved K = (s.mesh.cells (Fin.cast count K)).resolved)
    (basis : EnergyLeaf.BasisTables (q+1))
    (installed : (R.layouts K).bases = canonicalBases (D.mesh.box K))
    (degrees : ∀ i : D.mesh.resolved K, ((R.layouts K).layout i.val).degCoef < q+1)
    (radial : CellBasis.Checked basis.radial (if (D.mesh.box K).r₁ = 0 then 1 else 0)
      (D.mesh.box K).r₁ (D.mesh.box K).r₂)
    (height : CellBasis.Checked basis.height 0 (D.mesh.box K).z₁ (D.mesh.box K).z₂) :
    (energyTables s w count K resolved basis).Matches (withLeaves s w count R) := by
  apply energyTables_match s w count R K resolved basis _ degrees
  rw [installed]
  exact CellBasis.matches_canonical basis _ hbox radial height

end
end AlpogeBuckmaster.Translation.CellLeaf
