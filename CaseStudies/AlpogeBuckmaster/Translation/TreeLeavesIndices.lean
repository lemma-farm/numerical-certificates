import Translation.TreeAssembly

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

private def encodeParent (node : N ≃ Fin nodes) : Option N → ℤ
  | none => -1
  | some p => (node p).val

private theorem decode_index (ν : Fin nodes) : decodeNode nodes (ν.val : ℤ) = some ν :=
  (decodeNode_eq_some _ _).2 rfl

private theorem decode_parent_eq (node : N ≃ Fin nodes) (p : Option N) (ν : N) :
    decodeNode nodes (encodeParent node p) = some (node ν) ↔ p = some ν := by
  cases p with
  | none => simp [encodeParent, decodeNode]
  | some p => simp [encodeParent, decode_index, node.injective.eq_iff]

/-- Encode the paper tree's owners, parents, and columns around the computed leaf and front tables. -/
def treeEntryAssemblyTables (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : T.Slaved ⊕ T.Free ≃ Fin width) (forms : Tensor (Forms leaves width))
    (front : Tensor (Forms nodes width)) : AssemblyTables nodes leaves cols width where
  leafOwner o := (node (T.leafNode (leaf.symm (o 0)))).val
  leaf := forms
  parent o := encodeParent node (T.parent (node.symm (o 0)))
  front := front
  columnOwner o := (node (T.columnNode (col.symm (o 0)))).val
  column o := T.column (col.symm (o 1)) (coord.symm (o 0))

private theorem treeEntry_validTopology_iff (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : T.Slaved ⊕ T.Free ≃ Fin width) (forms : Tensor (Forms leaves width))
    (front : Tensor (Forms nodes width)) :
    ValidTopology (node T.root) (treeEntryAssemblyTables T node leaf col coord forms front) ↔
      T.parent T.root = none ∧ ∀ ν, T.parent ν = none → ν = T.root := by
  constructor
  · intro valid
    have root := valid.root_id
    simp only [treeEntryAssemblyTables, vecCoord, Fin.cases_zero, Equiv.symm_apply_apply] at root
    refine ⟨?_, ?_⟩
    · cases h : T.parent T.root <;> simp_all [encodeParent]
    · intro ν hp
      by_contra hν
      have h := valid.parent_valid (node ν) (node.injective.ne hν)
      simp [treeEntryAssemblyTables, vecCoord, hp, encodeParent, decodeNode] at h
  · rintro ⟨root, onlyRoot⟩
    constructor
    · simp [treeEntryAssemblyTables, vecCoord, root, encodeParent]
    · intro ν hν
      have h : T.parent (node.symm ν) ≠ none := by
        intro hn
        exact hν (by simpa using congrArg node (onlyRoot _ hn))
      cases hp : T.parent (node.symm ν) with
      | none => exact (h hp).elim
      | some p => simp [treeEntryAssemblyTables, vecCoord, hp, encodeParent, decode_index]
    · intro l
      simp [treeEntryAssemblyTables, vecCoord, decode_index]
    · intro c
      simp [treeEntryAssemblyTables, vecCoord, decode_index]

/-- For the concrete entry, the topology DSL checks the two parent conditions in the paper. -/
theorem treeEntry_topology_iff (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : T.Slaved ⊕ T.Free ≃ Fin width) (forms : Tensor (Forms leaves width))
    (front : Tensor (Forms nodes width)) :
    allPositive [[nodes],[leaves],[cols]] ((topology nodes leaves cols (node T.root)).eval
      (treeEntryAssemblyTables T node leaf col coord forms front).topologyArgs) ↔
      T.parent T.root = none ∧ ∀ ν, T.parent ν = none → ν = T.root :=
  (topology_iff _ _).trans (treeEntry_validTopology_iff T node leaf col coord forms front)

/-- The assembled leaf and child sum is the concrete paper tree's node input. -/
theorem treeEntry_assemble_nodeInput (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : T.Slaved ⊕ T.Free ≃ Fin width) (forms : Tensor (Forms leaves width))
    (front : Tensor (Forms nodes width))
    (leafAt : ∀ l i j, forms (formCoord (leaf l) (coord i) (coord j)) = T.leafForm l i j)
    (ν : T.Node) (i j : T.Slaved ⊕ T.Free) :
    ((assemble nodes leaves cols width).eval
      (treeEntryAssemblyTables T node leaf col coord forms front).assembleArgs).get .here
      (formCoord (node ν) (coord i) (coord j)) = (T.tree (decodeFront node coord front)).nodeInput ν i j := by
  classical
  let _ : Fintype T.Leaf := T.leafFintype
  let _ : Fintype T.Node := T.nodeFintype
  rw [assemble_input]
  simp only [Certificate.SignedTree.nodeInput, Matrix.add_apply, Matrix.sum_apply, Finset.sum_filter,
    Matrix.ite_apply, Matrix.zero_apply]
  dsimp only [TreeEntry.tree]
  congr 1
  · rw [← leaf.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    simp only [treeEntryAssemblyTables, vecCoord, Fin.cases_zero, Equiv.symm_apply_apply,
      decode_index, Option.some.injEq, node.injective.eq_iff, leafAt]
    by_cases h : T.leafNode l = ν <;> simp [h]
  · rw [← node.sum_comp]
    apply Finset.sum_congr rfl
    intro μ _
    simp only [treeEntryAssemblyTables, vecCoord, Fin.cases_zero, Equiv.symm_apply_apply,
      decode_parent_eq, decodeFront]
    by_cases h : T.parent μ = some ν <;> simp [h]

/-- The assembled negative columns retain exactly the columns owned by this paper node. -/
theorem treeEntry_assemble_nodeColumns (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : T.Slaved ⊕ T.Free ≃ Fin width) (forms : Tensor (Forms leaves width))
    (front : Tensor (Forms nodes width)) (ν : T.Node) (i : T.Slaved ⊕ T.Free) (c : T.Column) :
    ((assemble nodes leaves cols width).eval
      (treeEntryAssemblyTables T node leaf col coord forms front).assembleArgs).get (.next .here)
      (formCoord (node ν) (coord i) (col c)) = (T.tree (decodeFront node coord front)).nodeColumns ν i c := by
  rw [assemble_column]
  classical
  have column : (treeEntryAssemblyTables T node leaf col coord forms front).column
      (pairCoord (coord i) (col c)) = T.column c i := by
    change T.column (col.symm (col c)) (coord.symm (coord i)) = _
    simp
  have owner : decodeNode nodes
      ((treeEntryAssemblyTables T node leaf col coord forms front).columnOwner (vecCoord (col c))) =
        some (node ν) ↔ T.columnNode c = ν := by
    simp [treeEntryAssemblyTables, vecCoord, decode_index, node.injective.eq_iff]
  simp only [column, owner, Certificate.SignedTree.nodeColumns, TreeEntry.tree]
  by_cases h : T.columnNode c = ν <;> simp [h]

end
end AlpogeBuckmaster.Translation.SignedTree
