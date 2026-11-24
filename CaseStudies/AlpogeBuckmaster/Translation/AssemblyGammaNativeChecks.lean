import Translation.AssemblyGammaNativeProgram
import Translation.AssemblyGammaNativeResiduals

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks AssemblyElimination
open Breakdown.CellCert.CellAnalysis
open Matrix CellCalculusRecord
open private matrixEntries from Translation.AssemblyGammaNativeResiduals
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}
variable {P : TensorTy} {s : RowShift.Layout n} {width : Fin D.mesh.count → ℕ}

private theorem restriction_reindex {V : Type} [Fintype V] (e : V ≃ Fin n)
    (B : Matrix V (Fin r) ℂ) (F : Matrix V V ℂ) :
    (B.submatrix e.symm id)ᴴ * F.submatrix e.symm e.symm * B.submatrix e.symm id = Bᴴ * F * B := by
  change (Bᴴ).submatrix id e.symm * F.submatrix e.symm e.symm * B.submatrix e.symm id = _
  simp only [submatrix_mul_equiv, submatrix_id_id]

/-- Inputs to the numerical kept comparison are the native columns of the
same tree rows and the kept residual of the same packed assembly and coupling. -/
def keptInputs (L : Axes D R) (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P)
    (profiles : Profiles D degree) (columns : ∀ K, RangeColumn T K ≃ Fin (width K))
    (K : Fin D.mesh.count) : Tuple Tensor [CMat (L.cell K).vars (width K),CMat (L.cell K).vars (L.cell K).vars] :=
  let Y := decodePackedEntries L w s p
  let remainder := profiles.keptMatrix K (Y.coupling.pairing K) - (Y.assembly.blocks K).pairingKept
  .cons (matrixEntries ((rowColumns Y.rows columns K).submatrix (L.var K).symm id))
    (.cons (matrixTable (L.var K) remainder) .nil)

theorem keptRestriction_on_rows (L : Axes D R) (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P)
    (profiles : Profiles D degree) (columns : ∀ K, RangeColumn T K ≃ Fin (width K))
    (K : Fin D.mesh.count) :
    let Y := decodePackedEntries L w s p
    (keptRestriction (L.cell K).vars (width K)).eval (keptInputs L w s p profiles columns K) =
      .cons (keptTable profiles K Y.assembly (Y.coupling.pairing K) (rowColumns Y.rows columns K)) .nil := by
  intro Y
  let A := profiles.keptMatrix K (Y.coupling.pairing K) - (Y.assembly.blocks K).pairingKept
  let B := rowColumns Y.rows columns K
  change (keptRestriction _ _).eval (.cons (matrixEntries (B.submatrix (L.var K).symm id))
    (.cons (matrixEntries (A.submatrix (L.var K).symm (L.var K).symm)) .nil)) = _
  rw [keptRestriction_eval, restriction_reindex]
  rfl

/-- The ordinary weak-form test on the compiled restriction supplies the
kept field of `ChecksOn`. -/
theorem keptCheck_on_rows (L : Axes D R) (w : Tables L) (s : PackedSeeds P L T) (p : Tensor P)
    (profiles : Profiles D degree) (columns : ∀ K, RangeColumn T K ≃ Fin (width K))
    (K : Fin D.mesh.count)
    (test : AssemblyCellBlocks.Passes (weakForm (width K))
      (((keptRestriction (L.cell K).vars (width K)).eval (keptInputs L w s p profiles columns K)).get .here)) :
    let Y := decodePackedEntries L w s p
    AssemblyCellBlocks.Passes (weakForm (width K)) (keptTable profiles K Y.assembly (Y.coupling.pairing K) (rowColumns Y.rows columns K)) := by
  rw [keptRestriction_on_rows L w s p profiles columns K] at test
  exact test

/-- The unresolved test compares the exact native moment against the gamma
bound in the common coupling table. -/
theorem otherMargin_on_profiles (l : FiniteLayout P s k) (p : Tensor P)
    (same : l.toLayout.mesh p = D.mesh) (L : Axes D R) (c : AssemblyCouplingPacked.Layout P L)
    (K : Fin D.mesh.count) (ι : (L.cell K).modes) (label : ι.val ∈ l.pairLabels) (valid : IsCellBox (D.mesh.box K)) :
    let computed := gammaOtherMap l (K.cast (congrArg CellMesh.count same).symm) ⟨ι.val,label⟩
    (gammaMarginMap c K ι computed).eval (.cons p .nil) =
      .cons (realGramTable (((AssemblyCouplingPacked.decode c p).pairing K).gammaGram ι.val -
        (l.profiles p D same).gammaOther K ι.val)) .nil := by
  exact gammaMarginMap_eval c p K ι _ _ (gammaOtherMap_eval l p same K ⟨ι.val,label⟩ valid)

/-- The resolved test uses the same projection as the normal-moment program. -/
theorem resolvedMargin_on_profiles (l : FiniteLayout P s k) (p : Tensor P)
    (same : l.toLayout.mesh p = D.mesh) (L : Axes D R) (c : AssemblyCouplingPacked.Layout P L)
    (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (active : ι.val ∈ (L.cell K).modes)
    (label : ι.val ∈ l.pairLabels) (pr : ProjectionViews P R) (axis : Bool)
    (isAxis : axis = decide ((D.mesh.box K).r₁ = 0)) (valid : IsCellBox (D.mesh.box K)) :
    let computed := gammaResolvedMap l (K.cast (congrArg CellMesh.count same).symm) ⟨ι.val,label⟩ pr K ι axis
    (gammaMarginMap c K ⟨ι.val,active⟩ computed).eval (.cons p .nil) =
      .cons (realGramTable (((AssemblyCouplingPacked.decode c p).pairing K).gammaGram ι.val -
        (l.profiles p D same).gammaResolved (pr.decode p) K ι)) .nil := by
  exact gammaMarginMap_eval c p K ⟨ι.val,active⟩ _ _
    (gammaResolvedMap_eval l p same pr K ι label axis isAxis valid)

/-- Comparing the finite polynomial supports is sufficient for the incoming
pairing coefficients over a band label. -/
theorem bandSource_of_coefficients (profiles : Profiles D degree)
    (L : Axes D R) (w : Tables L) (K : Fin D.mesh.count) (ι : Label) (v : CellVars D R K) (j : Fin 12)
    (check : ∀ a ∈ (reference (D.mesh.box K) ((bandFields L w K).pairing ι v j)).support ∪
          (profiles.source K ι v j).support,
      (reference (D.mesh.box K) ((bandFields L w K).pairing ι v j)).coeff a =
        (profiles.source K ι v j).coeff a) :
    reference (D.mesh.box K) ((bandFields L w K).pairing ι v j) = profiles.source K ι v j := by
  classical
  apply MvPolynomial.ext
  intro a
  by_cases h : a ∈ (reference (D.mesh.box K) ((bandFields L w K).pairing ι v j)).support ∪
      (profiles.source K ι v j).support
  · exact check a h
  · rw [Finset.mem_union, not_or] at h
    rw [MvPolynomial.notMem_support_iff.mp h.1, MvPolynomial.notMem_support_iff.mp h.2]

end
end AlpogeBuckmaster.Translation.AssemblyGamma
