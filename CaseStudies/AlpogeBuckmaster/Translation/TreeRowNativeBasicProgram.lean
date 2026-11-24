import Translation.TreeRowNativeKey
import Translation.TreeCandidateKeyDictionaryProgram

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates RealNode Breakdown.CertCell CellCalculus Assembly
open Breakdown.CellCert.CellCoordinates (keyOf)
open CellCalculusRecord (FiniteLayout NativeVar)
open TreeCandidate.Program TreeCandidate.Static
noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 1300000

variable {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
variable {p : TreeCandidate.Static.Plan l}
    (q : KeyTable P shift p.keys) (cell : Values P P) (tree : Values P p.Data)

private def datumColumns (K : Fin n) (b : NativeVar shift K) : KeyColumns P :=
  fun c => cell.pipeMaps (datumKeyColumn l K b c)

def keyReasonRegions (K : Fin n) (b : NativeVar shift K) (addresses : PartCode p × PartCode p)
    (choice : TreeRowReason.EvaluationChoice) (parts : Parts p.slaved) :
    List (Region P (Tests p.width)) :=
  keyRegions p tree K b choice parts addresses (datumColumns (l := l) cell K b)
    (q.columnMap l cell)

end
end AlpogeBuckmaster.Translation.TreeRowNative
