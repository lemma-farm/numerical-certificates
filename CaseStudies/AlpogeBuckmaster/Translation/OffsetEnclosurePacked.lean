import Translation.OffsetEnclosureCandidate
import Translation.ReductionCandidateData

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates Breakdown Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open InstantiationCandidate (Layout)
open PotentialEntry (read read_pipe)
open private shiftInput_eval from Translation.CellConstants
noncomputable section

def updateEntries (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (B : ReductionEntries (count s)) :
    ReductionEntries (count s) :=
  {B with offset := withPackedOffset s m w B.offset}

def decodedEntries (s : Layout n) (m : ℕ) (w : Tensor (Data s m)) (B : ReductionEntries (count s)) :
    ReductionEntries (count s) :=
  ReductionCandidate.reduction s (baseData s m w) (updateEntries s m w B)

theorem adjointPrefix_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    adjointPrefix s w = InstantiationCandidate.baseData s (ReductionCandidate.core s w) := by
  simp only [adjointPrefix, adjointInput, instantiationInput]
  rfl

theorem shiftInput_read (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    read (shiftInput s) w = InstantiationCandidate.shiftTable s (ReductionCandidate.core s w) := by
  simp only [shiftInput, read_pipe]
  change read (ShapeCandidate.shiftInput s.base.base) (AdjointCandidate.baseData s.base (adjointPrefix s w)) = _
  rw [adjointPrefix_eq]
  exact congrArg (fun t => t.get .here) (shiftInput_eval s.base.base _)

theorem profile_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    profile s w = InstantiationCandidate.profile s (ReductionCandidate.core s w) := by
  unfold profile InstantiationCandidate.profile
  rw [shiftInput_read]

theorem adjoints_eq (s : Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    adjoints s w = AdjointCandidate.decodeAdjoint s.base
      (InstantiationCandidate.baseData s (ReductionCandidate.core s w)) := by
  unfold adjoints
  rw [adjointPrefix_eq]

/-- The exterior adjoint charge in the reduction bundle comes from the checked
suffix, while its adjoint field and matching sphere come from the same base. -/
theorem farAdjoint_of_decodedEntries (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (B : ReductionEntries (count s)) (j : Fin (count s)) (hj : (shiftLayout s).adjoint j = true)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (f : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs f.val) :
    let b := decodedEntries s m w.val B
    0 ≤ b.offset.farAdjoint j ∧
      periodLIntegral (fun t y => if b.profile.matchRadius < ‖y‖ then
        ‖shapeInfoField b.adjointFields.params (b.adjointFields.field j) t y‖ ^ 2 else 0) ≤
        ENNReal.ofReal ((b.offset.farAdjoint j)^2) := by
  have original := farAdjoint_of_witness s m w j hj agree
  rw [profile_eq, adjoints_eq] at original
  exact original

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
