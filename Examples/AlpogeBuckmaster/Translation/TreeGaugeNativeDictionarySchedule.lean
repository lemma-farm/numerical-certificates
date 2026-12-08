import Translation.TreeGaugeNativeLayout
import Translation.TreeCandidateProgramSubset
import Translation.TreeCandidateKeyDictionaryProgram

namespace AlpogeBuckmaster.Translation.TreeGaugePhysical
open NumericalCertificates RealNode Breakdown.CertCell
open TreeCandidate TreeCandidate.Static TreeCandidate.Program
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeGauge (pressureZero)
noncomputable section

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
  {p : Static.Plan l} {q : KeyTable P shift p.keys} (a : NativeLayout p q)

private def identityView : Values P P := .ret (.cons .here .nil)

def NativeLayout.withDictionaryRegions (tree : Values P p.Data) :
    List (Region P (Tests p.width)) :=
  a.regionsUsing (datumKeyColumn l) tree ++ q.dictionaryRegions l identityView a.address p.width

/-- All gauge and dictionary checks constrain the exact same packed tree
and geometric inputs. -/
def NativeLayout.withDictionary (tree : Values P p.Data) : Certificate P (Tests p.width) :=
  Program.certificate (a.withDictionaryRegions tree)

end
end AlpogeBuckmaster.Translation.TreeGaugePhysical
