import Translation.TreeCandidate
import Translation.CreditEvalEnergy

namespace AlpogeBuckmaster.Translation.CellHypothesis
open NumericalCertificates Breakdown.CertCell
open CellCalculus
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

/-- The credit matrix of each checked planar patch is the matrix used by the
signed tree. Rectangle coverage and side indices belong to this cell mesh. -/
structure CreditChecks (s : TreeCandidate.Layout R) (d : TreeCandidate.Tables s) where
  planar : ∀ j, ∃ dr dz, ∃ tables : CreditPatch.PlanarTables (R.creditPatch j) dr dz,
    tables.decode ((TreeCandidate.leafTables s d).credit j) = R.creditPatch j ∧
      CreditPatch.PlanarChecks tables ((TreeCandidate.leafTables s d).credit j)
  datum : ∀ j r, CreditEval.CreditDatumChecks R j r
  covers : ∀ j, ∃ nr nz, ∃ g : CreditEval.PatchCover D.mesh nr nz, g.Checks (R.creditPatch j)

end
end AlpogeBuckmaster.Translation.CellHypothesis
