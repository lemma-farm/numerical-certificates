import Translation.InstanceDataReduction

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

set_option maxHeartbeats 800000 in
theorem model_installed (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    let d := decodedData s w reps D count B
    InstanceModel.withModel s.model (polynomialData s w) d rfl = d := by
  cases D
  dsimp only at count
  subst n
  rfl

theorem model_facts (s : Layout n width c nE nM) (w : Tensor (Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (parameters s) (Fin c) nE nM) (count : D.mesh.count = n)
    (B : ReductionEntries (parameters s)) :
    InstanceModel.ModelFacts (decodedData s w reps D count B) :=
  model_installed s w reps D count B ▸
    InstanceModel.model_facts s.model (polynomialData s w) (decodedData s w reps D count B) rfl

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
