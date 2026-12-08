import Certificate.InstanceDataPins
import Certificate.LinkedPotentials

namespace AlpogeBuckmaster.Translation.InstanceData.LinkedPins
open NumericalCertificates
open LinkedPotentials (Layout Data Tests)
open private pull from Certificate.AppendBlock

abbrev pinLayout (s : Layout n) :
    InstanceDataPins.Layout (Data s) (LinkedPotentials.parameters s) n :=
  (LinkedPotentials.potentialLayout s).pinCells

/-- Verify conjugate closure on the very pin arrays already read by the
cumulative potential decoder. -/
def certificate (s : Layout n) : Certificate (Data s) (Tests s) where
  premise := (LinkedPotentials.certificate s).premise
  conclusion := (LinkedPotentials.certificate s).conclusion.inter
    (pull (LinkedPotentials.potentialArgs s) (InstanceDataPins.certificate (pinLayout s)).conclusion)

end AlpogeBuckmaster.Translation.InstanceData.LinkedPins
