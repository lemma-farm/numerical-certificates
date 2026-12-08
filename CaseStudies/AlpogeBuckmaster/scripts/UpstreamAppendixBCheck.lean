import UpstreamNativeAdjointCheck
import UpstreamNativeCellScalarsCheck
import UpstreamNativeCompanionsCheck
import Translation.CellReductionAppendixB
import Translation.CellReductionEntryChecked
import Translation.AppendixBChecks

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates Breakdown Breakdown.CertCell
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources AdjointDefectLayout coverReplay_of_pinned)
noncomputable section
set_option maxRecDepth 2500
set_option maxHeartbeats 1500000
attribute [local irreducible] withAdjoint withScalars EntryPrograms.withParent EntryPrograms.certificate join Region.Mem

variable {s : Layout n width c e m} {extra : ℕ} {record : Record s extra}
    (blocks : ScalarTail.Blocks s (Data s extra) degree terms) (src : Sources s (Data s extra))
    (z : CellLayout s extra record (scalarSources s extra blocks src))
    (rows : AdjointDefectLayout s (Data s extra))
    (entry : EntryLayout s z.source z.input envelopeDegree)

/-- Every passing tensor gives the paper's fifteen checks on its own decoded tuple. -/
theorem appendixB_of_witness (w : (appendixBCertificate blocks src z rows entry).witness) :
    let I := z.input.inputs s z.source w.val
    I.D.azimuthOrder = 19 ∧ Passes I := by
  intro I
  let base := withAdjoint blocks src z rows
  let programs := z.entryPrograms entry (entry.potentialRows z.radial z.height)
  have passed := programs.passParts base w
  let basePass : base.witness := ⟨w.val, fun x hx => passed.1 x hx⟩
  let entries : programs.certificate.witness := ⟨w.val, fun x hx => passed.2 x hx⟩
  let scalars := scalarsFromAdjoint blocks src z rows basePass
  let parent := cellPass blocks src z scalars
  have same : parent.val = entries.val := cellPass_val blocks src z scalars
  have checked := cell_and_scalars blocks src z scalars
  have cell := checked.2.2.1
  have defect := adjoint_checked blocks src z rows basePass
  have holds := z.entryConditions_of_pass entry entries coverReplay_of_pinned parent same cell.instance_entry cell.cell_conditions
  exact ⟨checked.1.reduction.base.azimuth,
    WeightEnclosure.Cumulative.EnclosureChecks.passes (I := I) checked.1 cell holds checked.2.2.2 checked.2.1 defect⟩

/-- Existence of a passing numerical tensor implies the authors' Appendix B existence statement. -/
theorem reportedExistence_of_valid (valid : (appendixBCertificate blocks src z rows entry).Valid) :
    ReportedExistence := by
  obtain ⟨t, pass⟩ := valid
  let checked : (appendixBCertificate blocks src z rows entry).witness := ⟨t, pass⟩
  have sound := appendixB_of_witness blocks src z rows entry checked
  exact ⟨z.input.inputs s z.source t, sound⟩

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.CellLayout.appendixB_of_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms appendixB_of_witness

/-- info: 'AlpogeBuckmaster.Translation.CellReduction.CellLayout.reportedExistence_of_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reportedExistence_of_valid

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
