import Translation.CellCalculusRecordReductionPreserve
import Translation.PairSurrogateModal

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates CellCalculusRecord
open InstanceData.Reduction (Layout)
open InstanceData.Reduction.Native (Sources)
open PairSurrogate.Native
noncomputable section

attribute [local irreducible] PairSurrogate.Native.reductionCertificate
  PairSurrogate.Native.PackedLayout.certificate CellMesh.certificate
  FiniteLayout.forReduction FiniteLayout.decodeWithPins FiniteLayout.pairSlack

set_option maxHeartbeats 650000 in
theorem installedSlack_of_witness
    (s : Layout n width c e m) (source : Sources s P)
    (a : PackedLayout (source.cells.forReduction s source.reduction))
    (w : (reductionCertificate s source a).witness) :
    ((source.cells.forReduction s source.reduction).pairSlack w.val).Checks :=
  (onReduction s source a).slack_checks (pairingWitness s source a w)

end
end AlpogeBuckmaster.Translation.CellReduction
