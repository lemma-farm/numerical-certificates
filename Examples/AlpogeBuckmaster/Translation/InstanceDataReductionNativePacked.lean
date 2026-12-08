import Translation.InstanceDataReductionNativeReplay
import Translation.ReductionEntriesPacked
import Auxiliary.AdjointEnclosurePack

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open PotentialEntry (read read_pipe)
noncomputable section

/-- Supply the original reduction prefix to the packed entry decoder by
construction. Only the offset coefficient and error block is a new view. -/
def entriesLayout (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offsetBlock : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]) :
    ReductionEntriesPacked.Layout P s.base shells where
  reduction := ((a.reduction.pipeMaps (ReductionView.reductionInput s.base s.model width)).pairMaps
    offsetBlock).pipeMaps (AdjointEnclosure.pack (ReductionOffset.width s.base)
      (OffsetEnclosure.blockWidth (parameters s) shells))
  defect := a.adjointDefects

private theorem entries_prefix (s : Reduction.Layout n width c e m) (a : Sources s P)
    (shells : ℕ) (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) :
    ReductionOffset.baseData s.base shells (read (entriesLayout s a shells b).reduction w) = root s (a.data w) := by
  let u := a.reduction.pipeMaps (ReductionView.reductionInput s.base s.model width)
  have args :
      (u.pairMaps b).eval (.cons w .nil) = .cons (root s (a.data w)) (.cons (read b w) .nil) := by
    rw [TensorMap.pairMaps_eval, CellCalculusRecord.projection_tuple u w,
      CellCalculusRecord.projection_tuple b w]
    change Tuple.cons (F := Tensor) (CellCalculusRecord.project u w) (.cons (read b w) .nil) = _
    have pref : read u w = root s (a.data w) := by rw [read_pipe]; rfl
    exact congrArg (fun x => Tuple.cons x (.cons (read b w) .nil)) pref
  change ReductionOffset.baseData s.base shells
    (read ((u.pairMaps b).pipeMaps (AdjointEnclosure.pack (ReductionOffset.width s.base)
      (OffsetEnclosure.blockWidth (parameters s) shells))) w) = _
  unfold PotentialEntry.read
  rw [TensorMap.pipeMaps_eval, args, AdjointEnclosure.pack_eval]
  exact AdjointEnclosure.pack_prefix _ _

def entries (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (offsetBlock : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) : ReductionEntries (parameters s) :=
  ReductionEntriesPacked.decode (entriesLayout s a shells offsetBlock) w

/-- Both records are recovered directly from the parent tensor. -/
def decodePacked (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) : CellLayerData (parameters s) (Fin c) e m :=
  replayData s a w reps (entries s a shells b w)

set_option maxHeartbeats 1200000 in
theorem entries_retained (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) :
    ReductionAdjoint.reduction s.base (root s (a.data w)) (entries s a shells b w) =
      entries s a shells b w := by
  rw [← entries_prefix s a shells b w]
  rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2400 in
/-- Replay the existing cumulative checks on the native records decoded from
one packed tensor, including the global error and offset and defect entries. -/
theorem instance_of_packed
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Reduction.Layout n width c e m) (a : Sources s P) (shells : ℕ)
    (b : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (globalError : TensorMap [P] [R0])
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    let u := a.data w
    let d := decodePacked s a shells b w reps
    let x := instanceData s u
    let r := root s u
    ReductionAdjoint.Checks d x (ReductionNumbers.decode s.base r globalError w)
      (entries s a shells b w) ∧
      Instance.IsInstanceEntry d x ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  have h := instance_of_pass regularity agree s a w reps (entries s a shells b w) globalError pass
  dsimp only at h
  rw [entries_retained s a shells b w] at h
  exact h

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
