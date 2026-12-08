import Translation.OffsetEnclosureDecodedFields
import Translation.OffsetEnclosureQuadratic
import Translation.ReductionEntriesPacked

namespace AlpogeBuckmaster.Translation.ReductionEntriesPacked
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open OffsetEnclosure
open PotentialEntry (read)
noncomputable section

set_option maxHeartbeats 1200000 in
theorem offsetFields {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P) :
    let raw := read l.reduction w
    let c := s.base.base
    let packed := extensionData c m (ReductionOffset.reductionView s) raw
    let b := baseData c m packed
    let B := decode l w
    profile c b = B.profile ∧
    InstantiationCandidate.decodePressure c (ReductionCandidate.core c b) = B.pressure ∧
    adjoints c b = B.adjointFields ∧
    linkedOffset c b (withPackedOffset c m packed B.offset) = B.offset := by
  intro raw c packed b B
  have hb : b = ReductionAdjoint.reductionData s (ReductionOffset.baseData s m raw) :=
    ReductionOffset.coefficientBase_eq s m raw
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [profile_eq, hb]
    rfl
  · rw [hb]
    rfl
  · rw [adjoints_eq, hb]
    rfl
  · calc
      _ = linkedOffset c (ReductionAdjoint.reductionData s (ReductionOffset.baseData s m raw))
          (withPackedOffset c m packed B.offset) :=
        congrArg (fun v => linkedOffset c v (withPackedOffset c m packed B.offset)) hb
      _ = (ReductionOffset.reduction s m raw B).offset := rfl
      _ = B.offset := congrArg ReductionEntries.offset (reduction_eq l w)

theorem offsetFields_of_read {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (raw : Tensor (ReductionOffset.Data s m)) (same : raw = read l.reduction w) :
    let c := s.base.base
    let packed := extensionData c m (ReductionOffset.reductionView s) raw
    let b := baseData c m packed
    let B := decode l w
    profile c b = B.profile ∧
    InstantiationCandidate.decodePressure c (ReductionCandidate.core c b) = B.pressure ∧
    adjoints c b = B.adjointFields ∧
    linkedOffset c b (withPackedOffset c m packed B.offset) = B.offset := by
  subst raw
  exact offsetFields l w

end
end AlpogeBuckmaster.Translation.ReductionEntriesPacked
