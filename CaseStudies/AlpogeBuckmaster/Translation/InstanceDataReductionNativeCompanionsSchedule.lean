import Translation.InstanceDataReductionNativeCompanionsProgram
import Translation.InstanceDataReductionNativeCompanionsRegions

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown Breakdown.CertCell
open CellReduction (SharedRows)
open WeightEnclosure.Cumulative (SecantLayout)
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (f : FarFieldView s a) (k : SecantLayout)

def potentialCompanionRows (other : SharedRows P) : SharedRows P :=
  ⟨_,potentialRegionCertificate s a⟩ :: other

theorem potentialRegionPass_of_companionWitness (other : SharedRows P)
    (w : (withCompanionChecks s a v f k (potentialCompanionRows s a other)).witness) :
    IncludedAt w.val (potentialRegionCertificate s a).premise
      (potentialRegionCertificate s a).conclusion :=
  SharedRows.pass (potentialCompanionRows s a other)
    (otherOfCompanionChecks s a v f k (potentialCompanionRows s a other) w)
    ⟨_,potentialRegionCertificate s a⟩ List.mem_cons_self

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
