import Translation.InstanceDataReductionNativeData

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

set_option maxHeartbeats 1000000 in
/-- Conjugate closure for the polynomial actuators used by the assembly rows
survives the model and reduction installations on the native data. -/
theorem actuators_closed (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    let seed := decodedData s a w reps B.offset
    let d := Reduction.decodedData s (a.data w) reps seed (mesh_count s a w reps B.offset) B
    ∀ i, (d.actuatorValues i).IsConjugateClosed d.mesh.box := by
  intro seed d i
  exact (InstanceModel.model_facts (a.actuator.layouts i) (a.actuator.data w i) d rfl).conjugate_closed.1

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
