import Certificate.OffsetEnclosureSpatial
import Translation.OffsetEnclosureReductionFields
import Translation.OffsetEnclosureDefect
import Translation.OffsetPairingMeasurable

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates
open OffsetEnclosure (coefficientProgram defectProgram shiftLayout coefficientRows Coefficient)
noncomputable section

/-- Test the concrete Cartesian coefficient and moving defect evaluators on
the single cumulative reduction, including the packed pairing and tail costs. -/
def checkedPrograms (s : ReductionAdjoint.Layout n) (m : ℕ) :
    Certificate (Data s m) (ReductionAdjoint.Tests s) :=
  withFields s m (coefficientProgram s.base.base) (defectProgram s.base.base)

def checkedPairing (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (checkedPrograms s m).witness)
    (j : Fin (count s)) (a : Coefficient (count s))
    (active : (shiftLayout s.base.base).adjoint j = true) (row : a ∈ coefficientRows (count s))
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :=
  OffsetEnclosure.pairingChecks_of_packed s.base.base m (coefficientProgram s.base.base)
    (pairWitness s m (coefficientProgram s.base.base) (defectProgram s.base.base) w) j a active row agree

def checkedTail (s : ReductionAdjoint.Layout n) (m : ℕ) (w : (checkedPrograms s m).witness) :=
  OffsetEnclosure.defectTail s.base.base m (defectProgram s.base.base)
    (defectWitness s m (coefficientProgram s.base.base) (defectProgram s.base.base) w)

end
end AlpogeBuckmaster.Translation.ReductionOffset
