import Translation.CellReductionEntryCompiler
import Translation.CellReductionInstalledTree

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout

open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native
open WeightEnclosure.Cumulative (withSecantCertificate sharedPrograms)
noncomputable section
set_option maxRecDepth 2400

variable {n width c e m extra envelopeDegree : ℕ}
variable {s : Layout n width c e m} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)

variable (l : EntryLayout s z.source z.input envelopeDegree)
  (companions : SharedRows (Data s extra))

/-- The entry suffix reuses the installed cell bases and secant enclosure. -/
def entryPrograms : EntryPrograms (Data s extra) :=
  l.programs z.radial z.height z.pivotBasis companions

abbrev withEntry (base : Certificate (Data s extra) tests) :=
  (z.entryPrograms l companions).withParent base

def entryCoverPass (w : (z.entryPrograms l companions).certificate.witness) :=
  let p := z.entryPrograms l companions
  let v := z.input
  coverOfCompanionChecks s z.source v l.farField
    (potentialCompanionRows s z.source companions) (p.companionsPass w)

def entryChargePass (w : (z.entryPrograms l companions).certificate.witness) :=
  beforeFarFieldChecks s z.source l.farField
    (beforeNativeCoverChecks s z.source z.input l.farField (z.entryCoverPass l companions w))

attribute [local irreducible] withSecantCertificate sharedPrograms withOffset withEnclosure
  CellLayout.certificate offsetPass Region.Mem

private theorem entryOffsetEnclosurePass
    (offset : (withOffset s extra z.programs z.input.reps z.secants z.source z.input.shells z.input.offset).witness) :
    let c := withSecantCertificate s (sharedPrograms s) z.input.reps z.secants.layout
    IncludedAt (z.source.data offset.val) c.premise c.conclusion :=
  let parent := enclosureOfOffset s extra z.programs z.input.reps z.secants z.source z.input.shells
    z.input.offset offset
  (enclosureOfCells s extra z.programs z.input.reps z.secants parent).property

/-- Entry replay uses the secant and enclosure checks already in the installed parent. -/
theorem entryEnclosurePass (w : z.certificate.witness) :
    let c := withSecantCertificate s (sharedPrograms s) z.input.reps z.secants.layout
    IncludedAt (z.source.data w.val) c.premise c.conclusion :=
  z.offsetPass_val w ▸ entryOffsetEnclosurePass z (z.offsetPass w)

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
