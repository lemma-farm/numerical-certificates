import Translation.CellReductionInstalledTree

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout

open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources)
noncomputable section

variable {s : Layout n width c e m} {extra : ℕ} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellReduction.CellLayout s extra record sources)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1000000 in
/-- Use the pivot bases from the installed prefix for the derived-row relation entries. -/
theorem entryPivotBasisPass (w : z.certificate.witness) :
    let check := (z.source.cells.forReduction s z.source.reduction).toLayout.pivotBasisCertificate z.pivotBasis
    IncludedAt w.val check.premise check.conclusion := by
  let wp := pivotsFromCover (s := s) (extra := extra) record z.basis z.pivotBasis z.inverse
    sources z.input z.secants z.cover (z.installedPass w)
  let check := basisFromPivots record z.rows z.basis z.pivotBasis z.inverse z.input.reps z.secants
    z.source z.input.shells z.input.offset wp
  exact check.property

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
