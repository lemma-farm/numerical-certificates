import Translation.TreeLeaves

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}

private def swapParts : T.Leaf → T.Leaf
  | .inl (.inl (some ⟨K,(p,q)⟩)) => .inl (.inl (some ⟨K,(q,p)⟩))
  | l => l

private def partners (leaf : T.Leaf ≃ Fin leaves) : Tensor (Flags leaves) :=
  fun o => (leaf (swapParts (leaf.symm (o 0)))).val

/-- The owner table used in assembly also supplies the owner of each transposed cell piece. -/
def PieceOwnerChecks (leaf : T.Leaf ≃ Fin leaves) (owner : Tensor (Flags leaves)) : Prop :=
  allPositive [[leaves]] ((matchLeafOwners leaves).eval (.cons owner (.cons (partners leaf) .nil)))

theorem pieceOwnerChecks_iff (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : T.Slaved ⊕ T.Free ≃ Fin width) (forms : Tensor (Forms leaves width))
    (front : Tensor (Forms nodes width)) :
    PieceOwnerChecks leaf (treeEntryAssemblyTables T node leaf col coord forms front).leafOwner ↔
      ∀ K p q, T.pieceNode K p q = T.pieceNode K q p := by
  classical
  let owner := (treeEntryAssemblyTables T node leaf col coord forms front).leafOwner
  let out := (matchLeafOwners leaves).eval (.cons owner (.cons (partners leaf) .nil))
  have check (o : Tuple Tensor [Vec leaves]) : allPositive [[leaves]] o ↔ ∀ u, 0 < o.get .here u := by
    cases o with | cons a o =>
    cases o
    simp only [allPositive, Tuple.get, and_true]
  have checkAt (l : T.Leaf) : out.get .here (vecCoord (leaf l)) =
      if T.leafNode l = T.leafNode (swapParts l) then 1 else 0 := by
    unfold out
    rw [matchLeafOwners_eval _ _ _ (leaf (swapParts l)) (by simp [partners, vecCoord])]
    simp [owner, treeEntryAssemblyTables, vecCoord, Fin.ext_iff.symm, node.injective.eq_iff]
  change allPositive [[leaves]] out ↔ _
  rw [check]
  constructor
  · intro h K p q
    let l : T.Leaf := .inl (.inl (some ⟨K,(p,q)⟩))
    have hl := h (vecCoord (leaf l))
    rw [checkAt] at hl
    by_contra neq
    simp [l, swapParts, TreeEntry.leafNode, neq] at hl
  · intro h u
    let l : T.Leaf := leaf.symm (u 0)
    have hu : u = vecCoord (leaf l) := by
      funext j
      refine Fin.cases ?_ (fun j => Fin.elim0 j) j
      exact (leaf.apply_symm_apply _).symm
    have same (l : T.Leaf) : T.leafNode l = T.leafNode (swapParts l) := by
      match l with
      | .inl (.inl (some ⟨K,(p,q)⟩)) => exact h K p q
      | .inl (.inl none) => rfl
      | .inl (.inr _) => rfl
      | .inr _ => rfl
    rw [hu, checkAt]
    simp [same l]

/-- Collect the topology, matching piece owners, pivot checks, and node enclosures on one front. -/
theorem treeConditions_of_checks (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) :
    let a := @Fintype.card T.Slaved T.slavedFintype
    let b := @Fintype.card T.Free T.freeFintype
    ∀ (coord : T.Slaved ⊕ T.Free ≃ Fin (a+b)) (forms : Tensor (Forms leaves (a+b)))
      (front : Tensor (Forms nodes (a+b))) (pivots : Tensor (PivotFlags nodes (a+b)))
      (slack : Tensor (Mat nodes (a+b))),
      (∀ ν i, i ∈ T.pivots ν ↔ pivots (pairCoord (node ν) (coord i)) ≠ 0) →
      (∀ ν i, T.slack ν i = slack (pairCoord (node ν) (coord i))) →
      (let d := treeEntryAssemblyTables T node leaf col coord forms front
       allPositive [[nodes],[leaves],[cols]] ((topology nodes leaves cols (node T.root)).eval d.topologyArgs) ∧
         PieceOwnerChecks leaf d.leafOwner) →
      PivotChecks a b cols (node T.root) pivots slack front →
      (∀ ν, letI := T.slavedFintype; letI := T.freeFintype
        Certificate.PassesNodeEnclosure (T.tree (decodeFront node coord front)) ν) →
      TreeConditionsGiven D R T := by
  intro a b coord forms front pivots slack own slackAt checks pivotChecks nodesPass
  obtain ⟨rootParent, onlyRoot⟩ := (treeEntry_topology_iff T node leaf col coord forms front).mp checks.1
  have colsCount : @Fintype.card T.Column T.columnFintype = cols := by
    let _ : Fintype T.Column := T.columnFintype
    simpa using Fintype.card_congr col
  have pivotPass := treeEntry_passesPivotCount T node coord pivots slack front own slackAt
    (by simpa only [colsCount] using pivotChecks)
  exact ⟨rootParent, onlyRoot, (pieceOwnerChecks_iff T node leaf col coord forms front).mp checks.2,
    ⟨decodeFront node coord front, nodesPass, pivotPass⟩⟩

end
end AlpogeBuckmaster.Translation.SignedTree
