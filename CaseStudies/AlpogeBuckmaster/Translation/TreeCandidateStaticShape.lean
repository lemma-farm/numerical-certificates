import Translation.TreeCandidateStaticAddresses
import Translation.TreeCandidateStaticPaper

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates SignedTree Breakdown.CertCell Breakdown.CertCell.CellCalculus
open CellCalculusRecord (FiniteLayout)
open Program
open private embed_cell embed_credit from Translation.TreeCandidateStaticAddresses
open private swapLeaf from Translation.TreeCandidatePackedTopology
open private Plan.swap from Translation.TreeCandidateStaticCompiler
noncomputable section

namespace Plan
variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} (p : Plan l)

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  FiniteLayout.withCharges FiniteLayout.decodeWithPins FiniteLayout.fields FiniteLayout.decode
  CellCalculusRecord.withPinProfiles Plan.realize

set_option maxHeartbeats 160000 in
theorem compiler_eq (w : Tensor Q)
    (D : CellLayerData k C nE nM) (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    Compiler.ofPaper (p.realize w D same keys) (p.codes w D same keys) = p.compiler := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    let D₀ : CellLayerData k C nE nM :=
      ⟨cert, pieces, bounds, given, givenHess, givenLabels, azimuthOrder, l.toLayout.mesh w, rows, model,
        modelErrors, charges, pinValues, actuatorValues, coercivity, formCoercivity, pinWeight⟩
    let R := l.decodeWithPins w D₀ rfl
    let s := p.realize w D₀ rfl keys
    let partner := fun i => ((s.leaf (swapLeaf (s := s) (s.leaf.symm i))).val : ℤ)
    have hpartner : partner = p.compiler.partner := by
      funext i
      change ((p.leaf (swapLeaf (s := s) (p.leaf.symm i))).val : ℤ) =
        ((p.leaf (Plan.swap p (p.leaf.symm i))).val : ℤ)
      generalize p.leaf.symm i = index
      rcases index with ((piece | null) | credit)
      · rcases piece with _ | ⟨K, u, v⟩ <;> rfl
      · rfl
      · rfl
    let cellAddress := fun K i => ((s.embeddingRow ⟨K,(s.cellRow K).symm i⟩).val : ℤ)
    have hcell : cellAddress = p.compiler.cellAddress := by
      funext K i
      exact congrArg (fun j : Fin l.embeddingCount => (j.val : ℤ)) (embed_cell (D := D₀) w rfl K i)
    let creditAddress := fun j i => ((s.embeddingRow
      ⟨R.creditOwner j i,.inl (.inl (R.creditCoord j i))⟩).val : ℤ)
    have hcredit : creditAddress = p.compiler.creditAddress := by
      funext j i
      exact congrArg (fun u : Fin l.embeddingCount => (u.val : ℤ)) (embed_credit w D₀ rfl j i)
    let part := fun K i => ((s.partOf K (s.cellRow K ((s.cellRow K).symm i))).val : ℤ)
    have hpart : part = p.compiler.part := by
      funext K i
      calc
        _ = ((s.partOf K i).val : ℤ) :=
          congrArg (fun j => ((s.partOf K j).val : ℤ)) ((s.cellRow K).apply_symm_apply i)
        _ = _ := rfl
    let c := p.codes w D₀ rfl keys
    let adjusted := { p.compiler with
      partner := partner
      cellAddress := cellAddress
      creditAddress := creditAddress
      part := part }
    calc
      Compiler.ofPaper s c = adjusted := by
        simp only [Compiler.ofPaper, adjusted, Plan.compiler, c, Plan.codes, s, Plan.realize]
        congr 1
      _ = p.compiler := by
        dsimp only [adjusted]
        rw [hpartner, hcell, hcredit, hpart]

end Plan
end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
