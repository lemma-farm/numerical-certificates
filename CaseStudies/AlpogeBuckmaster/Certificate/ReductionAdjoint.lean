import Certificate.AdjointEnclosureCandidate
import Certificate.FrozenEnclosureCandidate
import Certificate.LinkedPotentials

namespace AlpogeBuckmaster.Translation.ReductionAdjoint
open NumericalCertificates

structure Layout (n : ℕ) where
  base : LinkedPotentials.Layout n
  cubic : Fin (LinkedPotentials.parameters base) → Bool

def enclosure (s : Layout n) : AdjointEnclosure.Layout n := ⟨s.base.base.base,s.cubic⟩

abbrev width (s : Layout n) := FrozenEnclosureCandidate.potentialsWidth s.base + FrozenEnclosureCandidate.blockWidth s.base.base
abbrev Data (s : Layout n) := AdjointEnclosureCandidate.Data (enclosure s) (width s)
abbrev Tests (s : Layout n) := LinkedPotentials.Tests s.base

/-- Follow the reduction prefix to the adjoint block used by the linked
instantiation and the scaled reference certificate. -/
def reductionAdjointInput (s : InstantiationCandidate.Layout n) :
    TensorMap [ReductionCandidate.Data s] [AdjointCandidate.Data s.base] :=
  (AppendBlock.prefixMap (ReductionCandidate.width s) (ReductionCandidate.linksWidth s)).pipeMaps <|
    (ReferenceInstantiation.baseInput s).pipeMaps
      (AppendBlock.prefixMap (InstantiationCandidate.width s) (InstantiationCandidate.pressureWidth s))

def adjointInput (s : LinkedPotentials.Layout n) :
    TensorMap [FrozenEnclosureCandidate.CandidateData s] [AdjointCandidate.Data s.base.base] :=
  (AppendBlock.prefixMap (FrozenEnclosureCandidate.potentialsWidth s) (FrozenEnclosureCandidate.blockWidth s.base)).pipeMaps <|
    (AppendBlock.prefixMap (LinkedPotentials.width s) s.extraWidth).pipeMaps (reductionAdjointInput s.base)

def certificate (s : Layout n) : Certificate (Data s) (Tests s) :=
  AdjointEnclosureCandidate.extend (enclosure s) (FrozenEnclosureCandidate.certificate s.base) (adjointInput s.base)

end AlpogeBuckmaster.Translation.ReductionAdjoint
