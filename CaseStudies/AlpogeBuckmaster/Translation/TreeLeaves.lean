import Auxiliary.TreeLeaves
import Translation.TreeLeavesIndices

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
open ComplexNode (CMat)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

abbrev CellRow (R : CellCalculus.CellCalculusEntry D) (K : Fin D.mesh.count) :=
  CellCalculus.CellIndex D.mesh K (R.layouts K) (R.portCount K) k

structure LeafLayout (T : TreeEntry D R) (rows : Fin D.mesh.count → Nat) (total width nulls : Nat) where
  coord : T.Slaved ⊕ T.Free ≃ Fin width
  cellRow : ∀ K, CellRow R K ≃ Fin (rows K)
  embeddingRow : (Σ K, CellRow R K) ≃ Fin total
  partId : ∀ K, T.Part K ↪ ℤ
  null : T.NullPair ≃ Fin nulls

/-- All pieces of a cell use the same form. All cell and credit leaves read
their embedding rows from the same table. -/
structure LeafTables (R : CellCalculus.CellCalculusEntry D) (rows : Fin D.mesh.count → Nat)
    (total width nulls : Nat) where
  embedding : Tensor (CMat total width)
  cell : ∀ K, Tensor (CMat (rows K) (rows K))
  global : Tensor (Mat width width)
  null : Tensor (Forms nulls width)
  credit : ∀ j, Tensor (CMat (R.creditPatch j).dataCount (R.creditPatch j).dataCount)

variable {T : TreeEntry D R} {rows : Fin D.mesh.count → Nat} {total width nulls : Nat}

structure LeafTables.Matches (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) : Prop where
  embedding : ∀ K a i, d.embedding (pairCoord (e.embeddingRow ⟨K,a⟩) (e.coord i)) = T.embed K a i
  cell : ∀ K a b, d.cell K (pairCoord (e.cellRow K a) (e.cellRow K b)) = R.cellForm K a b
  global : ∀ i j, d.global (pairCoord (e.coord i) (e.coord j)) = T.globalLeaf i j
  null : ∀ p i j, d.null (formCoord (e.null p) (e.coord i) (e.coord j)) = T.nullPairForm p i j
  credit : ∀ j a b, d.credit j (pairCoord a b) = (R.creditPatch j).credit a b

private def cellAddress (e : LeafLayout T rows total width nulls) (K : Fin D.mesh.count) :
    Tensor (Flags (rows K)) :=
  fun a => (e.embeddingRow ⟨K,(e.cellRow K).symm (a 0)⟩).val

private def creditAddress (e : LeafLayout T rows total width nulls) (j : Fin R.creditCount) :
    Tensor (Flags (R.creditPatch j).dataCount) :=
  fun a => (e.embeddingRow ⟨R.creditOwner j (a 0),.inl (.inl (R.creditCoord j (a 0)))⟩).val

private def cellParts (e : LeafLayout T rows total width nulls) (K : Fin D.mesh.count) :
    Tensor (Flags (rows K)) :=
  fun a => e.partId K (T.partOf K ((e.cellRow K).symm (a 0)))

private def cellEmbedding (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (K : Fin D.mesh.count) : Tensor (CMat (rows K) width) :=
  ((gatherRows (rows K) total width).eval (.cons (cellAddress e K) (.cons d.embedding .nil))).get .here

private def creditEmbedding (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (j : Fin R.creditCount) :
    Tensor (CMat (R.creditPatch j).dataCount width) :=
  ((gatherRows _ total width).eval (.cons (creditAddress e j) (.cons d.embedding .nil))).get .here

private def cellPiece (d : LeafTables R rows total width nulls) (e : LeafLayout T rows total width nulls)
    (K : Fin D.mesh.count) (p q : T.Part K) : Tensor (CMat (rows K) (rows K)) :=
  ((maskCellPiece (rows K) (e.partId K p) (e.partId K q)).eval
    (.cons (cellParts e K) (.cons (d.cell K) .nil))).get .here

private def nullMatrix (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (p : T.NullPair) : Tensor (Mat width width) :=
  fun o => d.null (formCoord (e.null p) (o 0) (o 1))

private def LeafTables.value (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) : T.Leaf → Tensor (Mat width width)
  | .inl (.inl none) => d.global
  | .inl (.inl (some ⟨K,(p,q)⟩)) =>
      ((realPullback (rows K) width 1).eval (.cons (cellEmbedding d e K) (.cons (cellPiece d e K p q) .nil))).get .here
  | .inl (.inr (p,b)) => ((signedNull width b).eval (.cons (nullMatrix d e p) .nil)).get .here
  | .inr j => ((realPullback _ width 2).eval (.cons (creditEmbedding d e j) (.cons (d.credit j) .nil))).get .here

/-- Collect the global, cell, signed null-pair, and credit outputs in leaf order. -/
def LeafTables.forms (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (leaf : T.Leaf ≃ Fin leaves) : Tensor (Forms leaves width) :=
  fun o => d.value e (leaf.symm (o 0)) (pairCoord (o 1) (o 2))

private theorem cellEmbedding_at (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (K : Fin D.mesh.count)
    (a : CellRow R K) (i : T.Slaved ⊕ T.Free) :
    cellEmbedding d e K (pairCoord (e.cellRow K a) (e.coord i)) = T.embed K a i := by
  unfold cellEmbedding
  rw [gatherRows_eval _ _ _ _ (e.embeddingRow ⟨K,a⟩) (by simp [cellAddress, vecCoord])]
  exact h.embedding K a i

private theorem creditEmbedding_at (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (j : Fin R.creditCount)
    (a : Fin (R.creditPatch j).dataCount) (i : T.Slaved ⊕ T.Free) :
    creditEmbedding d e j (pairCoord a (e.coord i)) = T.creditEmbed j a i := by
  unfold creditEmbedding
  rw [gatherRows_eval _ _ _ _ (e.embeddingRow ⟨R.creditOwner j a,.inl (.inl (R.creditCoord j a))⟩) rfl]
  exact h.embedding (R.creditOwner j a) (.inl (.inl (R.creditCoord j a))) i

private theorem cellPiece_at (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (K : Fin D.mesh.count)
    (p q : T.Part K) (a b : CellRow R K) :
    cellPiece d e K p q (pairCoord (e.cellRow K a) (e.cellRow K b)) = T.pieceForm K p q a b := by
  classical
  unfold cellPiece
  rw [maskCellPiece_eval]
  simp [cellParts, vecCoord, (e.partId K).injective.eq_iff, h.cell, TreeEntry.pieceForm]

private theorem realPullback_paper {I V : Type} [Fintype I] [Fintype V]
    (row : I ≃ Fin rows') (coord : V ≃ Fin width) (scale : ℕ)
    (p : Tensor (CMat rows' width)) (q : Tensor (CMat rows' rows'))
    (P : Matrix I V ℂ) (Q : Matrix I I ℂ)
    (hp : ∀ a i, p (pairCoord (row a) (coord i)) = P a i)
    (hq : ∀ a b, q (pairCoord (row a) (row b)) = Q a b) (i j : V) :
    ((realPullback rows' width scale).eval (.cons p (.cons q .nil))).get .here (pairCoord (coord i) (coord j)) =
      (scale : ℝ) * realLeafForm P Q i j := by
  rw [realPullback_eval, realLeafForm, Matrix.mul_assoc]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  apply congrArg (fun z : ℂ => (scale : ℝ) * z.re)
  rw [← row.sum_comp (fun a => star (p (pairCoord a (coord i))) *
    ∑ b : Fin rows', q (pairCoord a b) * p (pairCoord b (coord j)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [← row.sum_comp (fun b => q (pairCoord (row a) b) * p (pairCoord b (coord j)))]
  simp only [hp, hq]

/-- Every generated entry equals its paper leaf form, including both signs of each null pair. -/
theorem LeafTables.forms_at (d : LeafTables R rows total width nulls) (e : LeafLayout T rows total width nulls)
    (h : d.Matches e) (leaf : T.Leaf ≃ Fin leaves) (l : T.Leaf) (i j : T.Slaved ⊕ T.Free) :
    d.forms e leaf (formCoord (leaf l) (e.coord i) (e.coord j)) = T.leafForm l i j := by
  let _ : Fintype T.Slaved := T.slavedFintype
  let _ : Fintype T.Free := T.freeFintype
  change d.value e (leaf.symm (leaf l)) (pairCoord (e.coord i) (e.coord j)) = _
  rw [Equiv.symm_apply_apply]
  match l with
  | .inl (.inl none) => exact h.global i j
  | .inl (.inl (some ⟨K,(p,q)⟩)) =>
    simpa only [LeafTables.value, TreeEntry.leafForm, Nat.cast_one, one_mul] using
      realPullback_paper (e.cellRow K) e.coord 1 _ _ (T.embed K) (T.pieceForm K p q)
        (cellEmbedding_at d e h K) (cellPiece_at d e h K p q) i j
  | .inl (.inr (p,b)) =>
    have atEntry : nullMatrix d e p (pairCoord (e.coord i) (e.coord j)) = T.nullPairForm p i j := h.null p i j
    rw [LeafTables.value, signedNull_eval]
    cases b <;> simp [TreeEntry.leafForm, atEntry]
  | .inr p =>
    simpa [LeafTables.value, TreeEntry.leafForm, Matrix.smul_apply, nsmul_eq_mul] using
      realPullback_paper (Equiv.refl _) e.coord 2 _ _ (T.creditEmbed p) (R.creditPatch p).credit
        (creditEmbedding_at d e h p) (h.credit p) i j

/-- Assemble the decoded cell, credit, global, and signed null forms at the paper node. -/
theorem LeafTables.nodeInput_at (d : LeafTables R rows total width nulls) (e : LeafLayout T rows total width nulls)
    (h : d.Matches e) (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (front : Tensor (Forms nodes width)) (ν : T.Node) (i j : T.Slaved ⊕ T.Free) :
    let tables := treeEntryAssemblyTables T node leaf col e.coord (d.forms e leaf) front
    ((assemble nodes leaves cols width).eval tables.assembleArgs).get .here
      (formCoord (node ν) (e.coord i) (e.coord j)) =
        (T.tree (decodeFront node e.coord front)).nodeInput ν i j :=
  treeEntry_assemble_nodeInput T node leaf col e.coord (d.forms e leaf) front (d.forms_at e h leaf) ν i j

end
end AlpogeBuckmaster.Translation.SignedTree
