import Translation.TreeCandidateKeySources
import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (FiniteLayout NativeVar)
open private datumType_eq from Translation.TreeRowNative
noncomputable section
set_option maxHeartbeats 900000

variable {s : RowShift.Layout n} {l : FiniteLayout Q s k}

private def skeletonNativeEquiv {M : CellMesh} (f : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (V : Fin M.count → Type)
    (vars : ∀ K, CellCalculus.CellVar M K (f.layouts K) = V K) :
    TreeGauge.SkeletonRow (f.toPaper D same) ≃ (Σ K, V K) :=
  (f.skeletonRows D same).symm.trans (Equiv.sigmaCongrRight fun K => Equiv.cast (vars K))

private theorem skeletonNativeEquiv_symm_apply {M : CellMesh} (f : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (V : Fin M.count → Type)
    (vars : ∀ K, CellCalculus.CellVar M K (f.layouts K) = V K) (a : Σ K, V K) :
    (skeletonNativeEquiv f D same V vars).symm a =
      (f.skeletonRows D same) ⟨a.1, cast (vars a.1).symm a.2⟩ :=
  rfl

private theorem skeletonNativeEquiv_apply {M : CellMesh} (f : CellCalculusRecord.Fields k M)
    (D : CellLayerData k C e m) (same : M = D.mesh) (V : Fin M.count → Type)
    (vars : ∀ K, CellCalculus.CellVar M K (f.layouts K) = V K)
    (K : Fin D.mesh.count) (a : CellCalculus.CellVar D.mesh K ((f.toPaper D same).layouts K))
    (tag : CellCalculus.CellVar D.mesh K ((f.toPaper D same).layouts K) =
      V (K.cast (congrArg CellMesh.count same).symm)) :
    skeletonNativeEquiv f D same V vars ⟨K,a⟩ =
      ⟨K.cast (congrArg CellMesh.count same).symm, cast tag a⟩ := by
  subst M
  rfl

/-- Locate paper skeleton variables in the native cell-variable coordinates. -/
def paperNativeEquiv (l : FiniteLayout Q s k) (w : Tensor Q)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) :
    TreeGauge.SkeletonRow (l.decodeWithPins w D same) ≃ (Σ K : Fin n, NativeVar s K) :=
  skeletonNativeEquiv (l.fields w D same) (l.withCharges w D same) same
    (NativeVar s) (l.toLayout.cellVar_eq w)

/-- The dictionary and row decoders interpret the same paper variable address. -/
theorem paperNativeEquiv_apply (l : FiniteLayout Q s k) (u : Tensor Q)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh u = D.mesh)
    (K : Fin D.mesh.count) (a : TreeRowNative.PaperVar l u D same K) :
    paperNativeEquiv l u D same ⟨K,a⟩ =
      ⟨TreeRowNative.nativeCell l u D same K, TreeRowNative.datumEquiv l u D same K a⟩ :=
  skeletonNativeEquiv_apply (l.fields u D same) (l.withCharges u D same) same
    (NativeVar s) (l.toLayout.cellVar_eq u) K a (datumType_eq l u D same K)

variable (l)

theorem paperNativeEquiv_symm_apply (u : Tensor Q) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh u = D.mesh) (a : Σ K : Fin n, NativeVar s K) :
    (paperNativeEquiv l u D same).symm a = paperDatum l u D same a.1 a.2 :=
  skeletonNativeEquiv_symm_apply (l.fields u D same) (l.withCharges u D same) same
    (NativeVar s) (l.toLayout.cellVar_eq u) a

/-- The row decoder's cell and datum addresses recover its original paper datum. -/
theorem paperDatum_at_native (u : Tensor Q) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh u = D.mesh) (K : Fin D.mesh.count)
    (b : TreeRowNative.PaperVar l u D same K) :
    paperDatum l u D same (TreeRowNative.nativeCell l u D same K)
      (TreeRowNative.datumEquiv l u D same K b) = ⟨K,b⟩ := by
  let a : Σ J : Fin n, NativeVar s J :=
    ⟨TreeRowNative.nativeCell l u D same K, TreeRowNative.datumEquiv l u D same K b⟩
  calc
    _ = (paperNativeEquiv l u D same).symm a :=
      (paperNativeEquiv_symm_apply l u D same a).symm
    _ = ⟨K,b⟩ :=
      (congrArg (paperNativeEquiv l u D same).symm (paperNativeEquiv_apply l u D same K b).symm).trans
        ((paperNativeEquiv l u D same).symm_apply_apply ⟨K,b⟩)

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
