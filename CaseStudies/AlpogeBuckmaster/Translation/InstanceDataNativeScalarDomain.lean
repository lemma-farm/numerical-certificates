import Translation.CellReductionNativeScalars
import Translation.InstanceScalarsDomain
import Translation.InstanceDataReductionNativePacked

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation

noncomputable section

set_option maxHeartbeats 950000 in
/-- The original reduction and the scalar domain and frame checks apply to
one native layer, using a single shared instance prefix. -/
theorem scalarDomain_of_prefix
    (s : Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (v : (InstanceScalars.certificate s).witness)
    (samePrefix : (InstanceScalars.instanceWitness s v).val = a.data w)
    (reps : Finset (ℤ × ℤ)) (shells : ℕ)
    (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
    (globalError : TensorMap [P] [R0])
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val) :
    let d := decodePacked s a shells offset w reps
    let B := entries s a shells offset w
    let N := ReductionNumbers.decode s.base (root s (a.data w)) globalError w
    CertificateScalars.DomainFrame d.cert ∧ ReductionAdjoint.Checks d (instanceData s (a.data w)) N B := by
  intro d B N
  let seed := decodedData s a w reps B.offset
  let count := mesh_count s a w reps B.offset
  let original := InstanceScalars.instanceWitness s v
  have pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion :=
    samePrefix ▸ original.property
  obtain ⟨base, _, mode⟩ := instance_of_packed regularity agree s a shells offset w reps globalError pass
  have replay : InstanceScalars.decodedData s v reps seed count B = d :=
    scalar_replay_eq s a w v samePrefix reps B
  have azimuth : d.azimuthOrder = ProfileKey.azimuthOrder := base.base.azimuth
  have mode' : Bridge.IsModeClass (InstanceScalars.decodedData s v reps seed count B).cert.symmetries
      ProfileKey.azimuthOrder := by
    rw [replay, ← azimuth]
    exact mode
  exact ⟨replay ▸ InstanceScalars.domainFrame s v reps seed count B mode', base⟩

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
