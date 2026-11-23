import Translation.InstanceDataReductionNativeData
import Translation.ReductionNumbers

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
noncomputable section

/-- Apply the cumulative overlays to a layer whose inputs are supplied by
the common tensor. The row layout determines its mesh count. -/
def replayData (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    CellLayerData (parameters s) (Fin c) e m :=
  Reduction.decodedData s (a.data w) reps (decodedData s a w reps B.offset) (mesh_count s a w reps B.offset) B

set_option maxHeartbeats 1200000 in
/-- The existing reduction and instance facts on the layer constructed directly
from the witness. The global error is read from the same tensor as the layer. -/
theorem instance_of_pass
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s))
    (globalError : TensorMap [P] [R0])
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    let u := a.data w
    let d := replayData s a w reps B
    let x := instanceData s u
    let r := root s u
    ReductionAdjoint.Checks d x (ReductionNumbers.decode s.base r globalError w)
      (ReductionAdjoint.reduction s.base r B) ∧
      Instance.IsInstanceEntry d x ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  intro u d x r
  let nums := ReductionNumbers.decode s.base r globalError w
  have h := Reduction.instance_of_witness regularity agree s ⟨u,pass⟩ reps
    (decodedData s a w reps B.offset) (mesh_count s a w reps B.offset) nums B
  change ReductionAdjoint.Checks d x (ReductionAdjoint.numbers s.base r nums)
      (ReductionAdjoint.reduction s.base r B) ∧ _ ∧ _ at h
  rwa [ReductionNumbers.retained] at h

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
