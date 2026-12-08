import Translation.TreeRowNative
import Translation.TreeCandidateStaticSources

namespace AlpogeBuckmaster.Translation.TreeRowNative
open NumericalCertificates Breakdown.CertCell CellCalculus
open CellCalculusRecord (FiniteLayout Fields Native NativeVar)
open private native_row from Translation.TreeCandidateStaticSources
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles

private theorem fieldVar_eq {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (K : Fin D.mesh.count) :
    CellVar D.mesh K ((f.toPaper D same).layouts K) =
      CellVar M (K.cast (congrArg CellMesh.count same).symm)
        (f.layouts (K.cast (congrArg CellMesh.count same).symm)) := by
  subst M
  rfl

private theorem fieldRow_at {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (K : Fin D.mesh.count) (b : CellVar D.mesh K ((f.toPaper D same).layouts K)) :
    f.paperRow D same K (.inl (.inl b)) = .inl (.inl (cast (fieldVar_eq f D same K) b)) := by
  subst M
  rfl

private theorem fieldEmbedding_at {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (K : Fin D.mesh.count)
    (b : CellIndex D.mesh K ((f.toPaper D same).layouts K) ((f.toPaper D same).portCount K) k) :
    f.paperEmbedding D same ⟨K,b⟩ =
      ⟨K.cast (congrArg CellMesh.count same).symm, f.paperRow D same K b⟩ := by
  subst M
  rfl

private theorem cell_cast_var {A B : Type} (eq : A = B) (ports k : ℕ) (b : A) :
    Equiv.cast (congrArg (fun T : Type => (T ⊕ Fin ports) ⊕ (Fin k ⊕ Fin k)) eq)
      (.inl (.inl b)) = .inl (.inl (cast eq b)) := by
  subst B
  rfl

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable (l : FiniteLayout Q shift k) (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh)

set_option maxHeartbeats 550000 in
private theorem datum_nativeRow (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    let i := nativeCell l w D same K
    let f := l.fields w D same
    Equiv.cast (l.toLayout.cellIndex_eq w i) (f.paperRow (l.withCharges w D same) same K (.inl (.inl b))) =
      (.inl (.inl (datumEquiv l w D same K b)) : Native shift l.ports k i) := by
  let F := l.fields w D same
  let X := l.withCharges w D same
  let i := nativeCell l w D same K
  let c := cast (fieldVar_eq F X same K) b
  let e := l.toLayout.cellVar_eq w i
  let g := Equiv.cast (l.toLayout.cellIndex_eq w i)
  have hc : cast e c = datumEquiv l w D same K b :=
    cast_cast (fieldVar_eq F X same K) e b
  exact (congrArg g (fieldRow_at F X same K b)).trans
    ((cell_cast_var e (l.ports i) k c).trans
      (congrArg (fun a : NativeVar shift i => (.inl (.inl a) : Native shift l.ports k i)) hc))

/-- The row-decoder datum has the same cell-form address as in the native plan. -/
theorem datum_address (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    l.paperRow w D same K (.inl (.inl b)) =
      l.cellRow (nativeCell l w D same K) (.inl (.inl (datumEquiv l w D same K b))) :=
  (native_row w D same K (.inl (.inl b))).trans
    (congrArg (l.cellRow (nativeCell l w D same K)) (datum_nativeRow l w D same K b))

set_option maxHeartbeats 600000 in
/-- The packed embedding lookup uses the original native variable address. -/
theorem datum_embedding (K : Fin D.mesh.count) (b : PaperVar l w D same K) :
    l.paperEmbedding w D same ⟨K,.inl (.inl b)⟩ =
      l.embeddingRow ⟨nativeCell l w D same K,.inl (.inl (datumEquiv l w D same K b))⟩ := by
  let i := nativeCell l w D same K
  let f := l.fields w D same
  let lift := Equiv.sigmaCongrRight (fun i : Fin n => Equiv.cast (l.toLayout.cellIndex_eq w i))
  unfold FiniteLayout.paperEmbedding
  change l.embeddingRow (lift (f.paperEmbedding (l.withCharges w D same) same ⟨K,.inl (.inl b)⟩)) = _
  rw [fieldEmbedding_at f (l.withCharges w D same) same K]
  exact congrArg (fun u => l.embeddingRow ⟨i,u⟩) (datum_nativeRow l w D same K b)

end
end AlpogeBuckmaster.Translation.TreeRowNative
