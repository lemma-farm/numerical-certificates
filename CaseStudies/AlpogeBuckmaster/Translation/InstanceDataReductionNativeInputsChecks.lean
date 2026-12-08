import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape
noncomputable section

set_option maxHeartbeats 1200000 in
/-- The complete dependent tuple has the original reduction checks, instance
entry and mode class whenever its reduction prefix passes. -/
theorem InputLayout.reduction_of_pass
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val)
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a) (w : Tensor P)
    (pass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion) :
    let I := v.inputs s a w
    ReductionAdjoint.Checks I.D I.X I.N I.B ∧ Instance.IsInstanceEntry I.D I.X ∧
      Bridge.IsModeClass I.D.cert.symmetries I.D.azimuthOrder := by
  dsimp only
  simp only [v.layer_eq s a w, v.instance_eq s a w, v.entries_eq s a w, v.numbers_eq s a w]
  exact instance_of_packed regularity agree s a v.shells v.offset w v.reps v.globalError pass

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
