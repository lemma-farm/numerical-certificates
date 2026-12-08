import Translation.CellReductionEntryReplay
import Translation.CellReductionEntryPotential
import Translation.CellReductionEntryTreeRows

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout

open NumericalCertificates Breakdown.CertCell CellCalculus
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources CoverReplay)
noncomputable section
set_option maxRecDepth 3000
set_option maxHeartbeats 1800000
set_option hygiene false

attribute [local irreducible] CellLayout.entryPrograms EntryPrograms.certificate

private theorem companionsIncluded (p : EntryPrograms P) (w : p.certificate.witness) :
    IncludedAt w.val p.companions.premise p.companions.conclusion :=
  (p.companionsPass w).property

variable {n width c e m extra envelopeDegree : ℕ}
variable {s : Layout n width c e m} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
    (l : EntryLayout s z.source z.input envelopeDegree)

local notation "comp" => l.potentialRows z.radial z.height
local notation "programs" => z.entryPrograms l comp
variable (w : (programs).certificate.witness)
local notation "I" => z.input.inputs s z.source w.val

/-- Replay all entry clauses on the native tuple using the fixed companion
tests and the already checked parent cell calculus. -/
theorem entryConditions_of_pass (H : CoverReplay c e m)
    (parent : z.certificate.witness) (same : parent.val = w.val)
    (inst : Instance.IsInstanceEntry (I).D (I).X)
    (cell : CellCalculusConditions (I).D (I).R) :
    CellLayerEntryConditions (I).D (I).R (I).T (I).N.globalError (I).Y := by
  have range := z.entryRangeMatches l comp w
  have parentRange := range
  have parentMesh := inst.rows.values.mesh_valid
  have branch := @companionsIncluded (Data s extra) (programs) w
  rw [← same] at parentRange branch parentMesh
  have potential := z.entryPotentialChecked_of_pass l parent
    (fun c rs u => let f := H.hessian c rs u; ⟨f.2.1,f.2.2.1,f.2.2.2.1,f.2.2.2.2.1⟩)
    branch parentMesh parentRange
  rw [same] at potential
  have reasons := z.entryTreeRows_of_pass l comp w parent same inst.rows cell
  exact z.entryConditions_of_companionReplays l comp w H parent same inst range cell potential reasons

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
