import Translation.InstanceDataReductionNativeCompanionsCoverTests

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates
open CellReduction (SharedRows)
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
  (f : FarFieldView s a)

/-- The other companion programs use the same parent tensor as the cover and
charge checks. Each program retains its own query domain. -/
def withCompanionChecks (other : SharedRows P) :=
  CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
    (withNativeCoverChecks s a v f) other.certificate

def coverOfCompanionChecks (other : SharedRows P) (w : (withCompanionChecks s a v f other).witness) :
    (withNativeCoverChecks s a v f).witness :=
  CellReduction.firstWitness _ _ _ _ w

def otherOfCompanionChecks (other : SharedRows P) (w : (withCompanionChecks s a v f other).witness) :
    other.certificate.witness :=
  CellReduction.lastWitness _ _ _ _ w

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
