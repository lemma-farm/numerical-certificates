import Translation.InstanceDataReductionNativeCompanionsCoverTests
import Certificate.InstanceDataReductionSecantCertificate

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates
open CellReduction (SharedRows)
open WeightEnclosure.Cumulative
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
  (f : FarFieldView s a) (k : SecantLayout)

/-- The native cover comparisons and enclosure share the same parent data.
The enclosure provides the speed inequalities needed by the lower samples. -/
def withCoverEnclosureChecks :=
  CellReduction.join (CellReduction.identityView P) a.reduction
    (withNativeCoverChecks s a v f) (withSecantCertificate s (sharedPrograms s) v.reps k)

def beforeCoverEnclosureChecks (w : (withCoverEnclosureChecks s a v f k).witness) :
    (withNativeCoverChecks s a v f).witness :=
  CellReduction.firstWitness _ _ _ _ w

def enclosureOfCoverChecks (w : (withCoverEnclosureChecks s a v f k).witness) :
    (withSecantCertificate s (sharedPrograms s) v.reps k).witness :=
  CellReduction.lastWitness _ _ _ _ w

/-- The other companion programs use the same parent tensor as the cover,
enclosure and charge checks. Each program retains its own query domain. -/
def withCompanionChecks (other : SharedRows P) :=
  CellReduction.join (CellReduction.identityView P) (CellReduction.identityView P)
    (withCoverEnclosureChecks s a v f k) other.certificate

def coverOfCompanionChecks (other : SharedRows P) (w : (withCompanionChecks s a v f k other).witness) :
    (withCoverEnclosureChecks s a v f k).witness :=
  CellReduction.firstWitness _ _ _ _ w

def otherOfCompanionChecks (other : SharedRows P) (w : (withCompanionChecks s a v f k other).witness) :
    other.certificate.witness :=
  CellReduction.lastWitness _ _ _ _ w

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
