import Translation.CellReductionChargeCertificate
import Translation.CellReductionJoin
import Translation.InstanceDataReductionNative
import Translation.CellCalculusRecordReductionPreserve

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell
noncomputable section

attribute [local irreducible] Reduction.certificate Region.Mem

/-- The reduction and charge rows query one parent tensor. Each branch
retains its own premise and test variables. -/
def withChargeChecks (s : Reduction.Layout n width c e m) (a : Sources s P) :=
  CellReduction.join a.reduction (CellReduction.identityView P) (Reduction.certificate s)
    (a.cells.forReduction s a.reduction).chargeCertificate

set_option maxHeartbeats 700000 in
theorem reductionPass_of_chargeWitness (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : (withChargeChecks s a).witness) :
    IncludedAt (a.data w.val) (Reduction.certificate s).premise (Reduction.certificate s).conclusion :=
  (CellReduction.firstWitness a.reduction (CellReduction.identityView P) (Reduction.certificate s)
    (a.cells.forReduction s a.reduction).chargeCertificate w).property

theorem chargePass_of_chargeWitness (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : (withChargeChecks s a).witness) :
    let l := a.cells.forReduction s a.reduction
    IncludedAt w.val l.chargeCertificate.premise l.chargeCertificate.conclusion :=
  (CellReduction.lastWitness a.reduction (CellReduction.identityView P) (Reduction.certificate s)
    (a.cells.forReduction s a.reduction).chargeCertificate w).property

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
