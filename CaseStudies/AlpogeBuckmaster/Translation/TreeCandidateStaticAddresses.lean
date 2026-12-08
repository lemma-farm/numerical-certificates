import Translation.TreeCandidateStaticSources
import Translation.CellCalculusRecordCreditIndices

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates SignedTree Breakdown.CertCell Breakdown.CertCell.CellCalculus
open CellCalculusRecord (FiniteLayout Fields)
open Program
open private native_row from Translation.TreeCandidateStaticSources
noncomputable section

namespace Plan
variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} (p : Plan l)

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles Plan.realize

private theorem paper_embedding_apply {M : CellMesh} (f : Fields k M) (D : CellLayerData k C nE nM)
    (same : M = D.mesh) (K : Fin D.mesh.count)
    (a : CellIndex D.mesh K ((f.toPaper D same).layouts K) ((f.toPaper D same).portCount K) k) :
    f.paperEmbedding D same ⟨K,a⟩ =
      ⟨K.cast (congrArg CellMesh.count same).symm, f.paperRow D same K a⟩ := by
  subst M
  rfl

private theorem paper_embedding_same {D : CellLayerData k C nE nM} (f : Fields k D.mesh)
    (K : Fin D.mesh.count) (a : CellIndex D.mesh K (f.layouts K) (f.portCount K) k) :
    f.paperEmbedding D rfl ⟨K,a⟩ = ⟨K,a⟩ := rfl

set_option maxHeartbeats 600000 in
private theorem native_embedding_apply {D : CellLayerData k C nE nM} (w : Tensor Q)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (a : SignedTree.CellRow (l.decodeWithPins w D same) K) :
    let i : Fin n := K.cast (congrArg CellMesh.count same).symm
    let f := l.fields w D same
    l.paperEmbedding w D same ⟨K,a⟩ = l.embeddingRow
      ⟨i, Equiv.cast (l.toLayout.cellIndex_eq w i) (f.paperRow (l.withCharges w D same) same K a)⟩ := by
  let i : Fin n := K.cast (congrArg CellMesh.count same).symm
  let f := l.fields w D same
  let lift := Equiv.sigmaCongrRight (fun i : Fin n => Equiv.cast (l.toLayout.cellIndex_eq w i))
  unfold FiniteLayout.paperEmbedding
  change l.embeddingRow (lift (f.paperEmbedding (l.withCharges w D same) same ⟨K,a⟩)) = _
  rw [paper_embedding_apply f (l.withCharges w D same) same K a]
  rfl

set_option maxHeartbeats 1200000 in
private theorem embed_cell {D : CellLayerData k C nE nM} (w : Tensor Q)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count)
    (i : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) :
    let K' := K.cast (congrArg CellMesh.count same).symm
    l.paperEmbedding w D same ⟨K, (l.paperRow w D same K).symm i⟩ =
      l.embeddingRow ⟨K', (l.cellRow K').symm i⟩ := by
  let j : Fin n := K.cast (congrArg CellMesh.count same).symm
  let f := l.fields w D same
  let a := (l.paperRow w D same K).symm i
  let x := Equiv.cast (l.toLayout.cellIndex_eq w j) (f.paperRow (l.withCharges w D same) same K a)
  have index : l.cellRow j x = i :=
    (native_row (l := l) w D same K a).symm.trans ((l.paperRow w D same K).apply_symm_apply i)
  have hx : x = (l.cellRow j).symm i := (l.cellRow j).injective
    (index.trans ((l.cellRow j).apply_symm_apply i).symm)
  change l.paperEmbedding w D same ⟨K,a⟩ = l.embeddingRow ⟨j,(l.cellRow j).symm i⟩
  rw [native_embedding_apply (l := l) w same K a]
  exact congrArg (fun u => l.embeddingRow ⟨j,u⟩) hx

private theorem cast_variable {A B : Type} (e : A = B) (m k : ℕ) (x : B) :
    cast (congrArg (fun V : Type => (V ⊕ Fin m) ⊕ (Fin k ⊕ Fin k)) e)
      (.inl (.inl (cast e.symm x))) = .inl (.inl x) := by
  subst A
  rfl

set_option maxHeartbeats 550000 in
private theorem embed_credit (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (j : Fin (l.decodeWithPins w D same).creditCount)
    (i : Fin ((l.decodeWithPins w D same).creditPatch j).dataCount) :
    let R := l.decodeWithPins w D same
    let j' := Packed.creditIndex l w D same j
    let i' := i.cast (congrArg Bridge.CreditPatch.dataCount (Packed.creditPatchWithPins_at l w D same j))
    let K := l.creditOwner j' i'
    l.paperEmbedding w D same ⟨R.creditOwner j i, .inl (.inl (R.creditCoord j i))⟩ =
      l.embeddingRow ⟨K,.inl (.inl (l.creditCoord j' i'))⟩ := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let D₀ : CellLayerData k C nE nM :=
      ⟨cert, pieces, bounds, given, givenHess, givenLabels, azimuthOrder, l.toLayout.mesh w, rows, model,
        modelErrors, charges, pinValues, actuatorValues, coercivity, formCoercivity, pinWeight⟩
    let R := l.decodeWithPins w D₀ rfl
    let K := l.creditOwner j i
    let f := l.fields w D₀ rfl
    let D' := l.withCharges w D₀ rfl
    let lift := Equiv.sigmaCongrRight (fun a : Fin n => Equiv.cast (l.toLayout.cellIndex_eq w a))
    let x : CellIndex D'.mesh (R.creditOwner j i) (f.layouts (R.creditOwner j i))
        (f.portCount (R.creditOwner j i)) k := .inl (.inl (R.creditCoord j i))
    change l.embeddingRow (lift (f.paperEmbedding D' rfl ⟨R.creditOwner j i,x⟩)) =
      l.embeddingRow ⟨K,.inl (.inl (l.creditCoord j i))⟩
    rw [paper_embedding_same (D := D') f (R.creditOwner j i) x]
    have coord : R.creditCoord j i = cast (l.toLayout.cellVar_eq w K).symm (l.creditCoord j i) :=
      eq_of_heq (CellCalculusRecord.decodeCreditCoord l w D₀ rfl j i)
    change l.embeddingRow ⟨K, Equiv.cast (l.toLayout.cellIndex_eq w K)
      (.inl (.inl (R.creditCoord j i)))⟩ = _
    rw [Equiv.cast_apply, coord]
    exact congrArg (fun a => l.embeddingRow ⟨K,a⟩)
      (cast_variable (l.toLayout.cellVar_eq w K) (l.ports K) k (l.creditCoord j i))

end Plan
end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
