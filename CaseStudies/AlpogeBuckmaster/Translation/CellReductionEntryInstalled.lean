import Translation.CellReductionEntryCompiler
import Translation.CellReductionInstalledTree

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout

open NumericalCertificates
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native
noncomputable section
set_option maxRecDepth 2400

variable {n width c e m extra envelopeDegree : ℕ}
variable {s : Layout n width c e m} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)

variable (l : EntryLayout s z.source z.input envelopeDegree)
  (companions : SharedRows (Data s extra))

/-- The entry suffix reuses the installed cell bases and secant enclosure. -/
def entryPrograms : EntryPrograms (Data s extra) :=
  l.programs z.radial z.height z.pivotBasis z.secants.layout companions

abbrev withEntry (base : Certificate (Data s extra) tests) :=
  (z.entryPrograms l companions).withParent base

def entryCoverPass (w : (z.entryPrograms l companions).certificate.witness) :=
  let p := z.entryPrograms l companions
  let v := z.input
  coverOfCompanionChecks s z.source v l.farField z.secants.layout
    (potentialCompanionRows s z.source companions) (p.companionsPass w)

def entryChargePass (w : (z.entryPrograms l companions).certificate.witness) :=
  beforeFarFieldChecks s z.source l.farField
    (beforeNativeCoverChecks s z.source z.input l.farField
      (beforeCoverEnclosureChecks s z.source z.input l.farField z.secants.layout
        (z.entryCoverPass l companions w)))

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
