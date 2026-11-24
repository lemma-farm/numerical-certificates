import Translation.CellCalculusRecordReductionPreserve
import Translation.PairSurrogateModal
import Translation.PairSurrogatePackedTables

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates Breakdown.CertCell CellCalculusRecord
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

set_option maxHeartbeats 90000 in
/-- The installed slack check bounds the cost in each decoded cell. -/
theorem kappa_of_slack {l : FiniteLayout P shift k} (w : Tensor P)
    (d : CellLayerData k C e m) (same : l.toLayout.mesh w = d.mesh) (pass : (l.pairSlack w).Checks)
    (K : Fin (l.withCharges w d same).mesh.count) : 0 ≤ (l.decodeWithPins w d same).kappaCost K := by
  let i := localIndex (l := l) w d same K
  have equal : (l.decodeWithPins w d same).kappaCost K = (l.pairSlack w).kappaAt i :=
    (slack_at (l := l) w d same K).2.2
  exact le_of_le_of_eq ((l.pairSlack w).kappaAt_nonneg pass i) equal.symm

end
end AlpogeBuckmaster.Translation.CellReduction
