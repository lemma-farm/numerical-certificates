import Translation.InstanceDataReduction
import Translation.ReductionScalars

namespace AlpogeBuckmaster.Translation.ReductionNumbers
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CertCell.GivenShape
noncomputable section

/-- The last scalar is the global error shared by the tree, pairing, and
cell-layer tests. The other three numbers already live in the shift prefix. -/
def decode (s : ReductionAdjoint.Layout n) (root : Tensor (ReductionAdjoint.Data s))
    (globalError : TensorMap [P] [R0]) (w : Tensor P) : CoerciveNumbers :=
  let shape := ReductionScalars.shape s
  let raw := ReductionScalars.baseShape s root
  { epsSup := CertificateScalars.value shape raw .epsSup
    epsGradSup := CertificateScalars.value shape raw .epsGradSup
    ratio := CertificateScalars.value shape raw .ratio
    globalError := ((globalError.eval (.cons w .nil)).get .here) (fun i => Fin.elim0 i) }

theorem retained (s : ReductionAdjoint.Layout n) (r : Tensor (ReductionAdjoint.Data s))
    (g : TensorMap [P] [R0]) (w : Tensor P) :
    ReductionAdjoint.numbers s r (decode s r g w) = decode s r g w := rfl

/-- Full instance soundness with all four coercivity numbers decoded. -/
theorem instance_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : InstanceData.Reduction.Layout n width c e m)
    (g : TensorMap [InstanceData.Reduction.Data s] [R0]) (w : (InstanceData.Reduction.certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s)) :
    let d := InstanceData.Reduction.decodedData s w.val reps D count B
    let x := InstanceData.Reduction.instanceData s w.val
    let r := InstanceData.Reduction.root s w.val
    ReductionAdjoint.Checks d x (decode s.base r g w.val) (ReductionAdjoint.reduction s.base r B) ∧
      Instance.IsInstanceEntry d x ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  let r := InstanceData.Reduction.root s w.val
  have h := InstanceData.Reduction.instance_of_witness regularity agree s w reps D count
    (decode s.base r g w.val) B
  rwa [retained] at h

end
end AlpogeBuckmaster.Translation.ReductionNumbers
