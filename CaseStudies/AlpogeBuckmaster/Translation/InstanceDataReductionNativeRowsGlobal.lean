import Translation.InstanceDataReductionNativeRows
import Translation.InstanceDataReductionNativeGlobalViews

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell TreeCandidate.Program
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)

set_option maxHeartbeats 650000 in
/-- Compare the native global matrix against the original scalar columns
and the same global error used in the assembled input. -/
theorem InputLayout.global_of_witness
    (test : (v.rowPlan.globalCertificate v.treeInput (v.globalScalars s a)).witness) :
    let w := test.val
    let I := v.inputs s a w
    let d := v.treeTables s a w
    TreeRowConditions.GlobalPasses d.global
      (fun i => finSumFinEquiv (.inl (v.rowPlan.kappa i)))
      (fun i => finSumFinEquiv (.inr (v.rowPlan.zeta i)))
      I.D.coercivity I.D.cert.multiplierWeight I.D.pinWeight I.N.globalError := by
  intro w I d
  have pass := v.rowPlan.global_of_witness w (v.layerSource s a w) (v.sameMesh s a w)
    (v.keyValues s a w) v.treeInput (v.globalScalars s a) test
  rw [v.coercivity_at s a w, v.weight_at s a w, v.pinWeight_at s a w, v.globalError_at s a w] at pass
  exact pass

theorem InputLayout.freeMap_of_witness
    (test : (v.rowPlan.globalCertificate v.treeInput (v.globalScalars s a)).witness) :
    TreeGauge.EntriesVanish (fun o => ((v.treeTables s a test.val).freeMap o : ℂ)) :=
  v.rowPlan.free_of_witness test.val (v.layerSource s a test.val) (v.sameMesh s a test.val)
    (v.keyValues s a test.val) v.treeInput (v.globalScalars s a) test

theorem InputLayout.kappa_of_witness
    (test : (v.rowPlan.globalCertificate v.treeInput (v.globalScalars s a)).witness)
    (i : Fin (Reduction.parameters s)) :
    let W := v.rowsLayout s a test.val
    let T := v.treeLayout s a test.val
    (T.evalCell (W.kappa i)).isNone = true ∧ T.evalKappa (W.kappa i) = some i :=
  v.rowPlan.kappa_of_witness test.val (v.layerSource s a test.val) (v.sameMesh s a test.val)
    (v.keyValues s a test.val) v.treeInput (v.globalScalars s a) test i

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
