import Translation.ReductionEntriesPacked

namespace AlpogeBuckmaster.Translation.ReductionEntriesPacked
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem
open PotentialEntry (read)

set_option maxHeartbeats 350000 in
/-- Replay the original reduction checks with every reduction entry supplied
by the common parent tensor. -/
theorem checks_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    {s : ReductionAdjoint.Layout n} {m : ℕ} (l : Layout P s m) (w : Tensor P)
    (checked : (ReductionAdjoint.certificate s).witness)
    (same : checked.val = ReductionOffset.baseData s m (read l.reduction w))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM) (cells : D.mesh.count = n)
    (X : Instance.InstanceData (count s) C nE nM) (N : CoerciveNumbers) :
    let root := ReductionOffset.baseData s m (read l.reduction w)
    ReductionAdjoint.Checks (decodedData l w reps D cells) (ReductionAdjoint.instanceData s root X)
      (ReductionAdjoint.numbers s root N) (decode l w) := by
  let raw := read l.reduction w
  let D' := AdjointDefectScalars.withTotals l.defect w D
  let B' := ReductionOffset.entriesInput s m raw (decode l w)
  let replay (v : Tensor (ReductionAdjoint.Data s)) :=
    ReductionAdjoint.Checks (ReductionAdjoint.decodedData s v reps D' cells B')
      (ReductionAdjoint.instanceData s v X) (ReductionAdjoint.numbers s v N) (ReductionAdjoint.reduction s v B')
  have verified : replay checked.val :=
    ReductionAdjoint.checks_of_witness regularity agree s checked reps D' cells X N B'
  let root := ReductionOffset.baseData s m raw
  have h : replay root := Eq.mp (congrArg replay same) verified
  let checks (B : ReductionEntries (count s)) :=
    ReductionAdjoint.Checks (decodedData l w reps D cells) (ReductionAdjoint.instanceData s root X)
      (ReductionAdjoint.numbers s root N) B
  have old : checks (ReductionOffset.reduction s m raw (decode l w)) := h
  exact Eq.mp (congrArg checks (reduction_eq l w)) old

end AlpogeBuckmaster.Translation.ReductionEntriesPacked
