import Translation.InstanceDataReductionNativePacked

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open PotentialEntry (read read_pipe)
noncomputable section

/-- Project the linked profile, adjoint and potential blocks from the same
native candidate that supplies the decoded paper entries. -/
def linkedPrefix (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [LinkedPotentials.Data s.base.base] :=
  let root := a.reduction.pipeMaps (ReductionView.reductionInput s.base s.model width)
  let frozen := root.pipeMaps (AppendBlock.prefixMap (ReductionAdjoint.width s.base)
    (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s.base)))
  frozen.pipeMaps (AppendBlock.prefixMap (FrozenEnclosureCandidate.potentialsWidth s.base.base)
    (FrozenEnclosureCandidate.blockWidth s.base.base.base))

theorem linkedPrefix_read (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    read (linkedPrefix s a) w = FrozenEnclosureCandidate.potentialData s.base.base
      (ReductionAdjoint.baseData s.base (root s (a.data w))) := by
  unfold linkedPrefix
  erw [read_pipe, read_pipe, read_pipe]
  rfl

set_option maxHeartbeats 1500000

def nativeLinkedWitness (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    (LinkedPotentials.certificate s.base.base).witness :=
  FrozenEnclosureCandidate.potentialWitness s.base.base
    (ReductionAdjoint.baseWitness s.base (Reduction.rootWitness s ⟨a.data w,pass⟩))

private theorem nativeLinkedWitness_val (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    (nativeLinkedWitness s a w pass).val = FrozenEnclosureCandidate.potentialData s.base.base
      (ReductionAdjoint.baseData s.base (root s (a.data w))) := rfl

theorem nativeLinkedWitness_read (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    PotentialEntry.read (linkedPrefix s a) w = (nativeLinkedWitness s a w pass).val :=
  (linkedPrefix_read s a w).trans (nativeLinkedWitness_val s a w pass).symm

private theorem reductionDefect_linked (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (B : ReductionEntries (ReductionAdjoint.parameters s)) :
    (LinkedPotentials.reduction s.base (FrozenEnclosureCandidate.potentialData s.base
      (ReductionAdjoint.baseData s w)) B).adjointDefect =
      (ReductionAdjoint.reduction s w B).adjointDefect := rfl

attribute [local irreducible] nativeLinkedWitness entries ReductionAdjoint.reduction LinkedPotentials.reduction

theorem nativeLinkedRows
    (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    let R := entries s a shells b w
    (LinkedPotentials.reduction s.base.base (nativeLinkedWitness s a w pass).val R).adjointDefect = R.adjointDefect := by
  intro R
  have h := reductionDefect_linked s.base (root s (a.data w)) R
  have v := nativeLinkedWitness_val s a w pass
  have mapped := congrArg (fun t => (LinkedPotentials.reduction s.base.base t R).adjointDefect) v
  exact (mapped.trans h).trans (congrArg ReductionEntries.adjointDefect (entries_retained s a shells b w))



end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
