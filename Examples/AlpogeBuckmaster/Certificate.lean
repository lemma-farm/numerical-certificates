import Translation.CellReductionInstalledAdjoint
import Translation.CellReductionEntryInstalled
import Translation.CellReductionEntryPotentialSchedule

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources AdjointDefectLayout)
noncomputable section

/-- The Appendix B program reads one tensor. Its entry checks use the same bases,
mesh, signed tree and error allowance as the cell and scalar checks. -/
def appendixBCertificate {s : Layout n width c e m} {extra : ℕ} {record : Record s extra}
    (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra))
    (z : CellLayout s extra record (scalarSources s extra blocks src))
    (rows : AdjointDefectLayout s (Data s extra))
    (entry : EntryLayout s z.source z.input envelopeDegree) :=
  z.withEntry entry (entry.potentialRows z.radial z.height) (withAdjoint blocks src z rows)

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
