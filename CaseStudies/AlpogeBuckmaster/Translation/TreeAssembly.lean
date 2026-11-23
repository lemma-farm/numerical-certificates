import Auxiliary.TreeAssembly
import Translation.TreePivot

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode
noncomputable section

variable {A B : Type}

/-- Decode the assembly tables on the finite index types of the paper tree. -/
def withAssemblyTables (T : Breakdown.CertCell.Certificate.SignedTree A B)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : A ⊕ B ≃ Fin width) (d : AssemblyTables nodes leaves cols width) :
    Breakdown.CertCell.Certificate.SignedTree A B :=
  { T with
    leafForm := decodeFront leaf coord d.leaf
    leafNode := fun l => node.symm ((decodeNode nodes (d.leafOwner (vecCoord (leaf l)))).getD (node T.root))
    parent := fun ν => (decodeNode nodes (d.parent (vecCoord (node ν)))).map node.symm
    front := decodeFront node coord d.front
    columnNode := fun c => node.symm ((decodeNode nodes (d.columnOwner (vecCoord (col c)))).getD (node T.root))
    column := fun c i => d.column (pairCoord (coord i) (col c)) }

theorem decoded_topology (T : Breakdown.CertCell.Certificate.SignedTree A B)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : A ⊕ B ≃ Fin width) (d : AssemblyTables nodes leaves cols width)
    (h : ValidTopology (node T.root) d) :
    let U := withAssemblyTables T node leaf col coord d
    U.parent U.root = none ∧ ∀ ν, U.parent ν = none → ν = U.root := by
  constructor
  · change (decodeNode nodes (d.parent (vecCoord (node T.root)))).map node.symm = none
    rw [h.root_id]
    simp [decodeNode]
  · intro ν noParent
    change ν = T.root
    by_contra hν
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp (h.parent_valid (node ν) (node.injective.ne hν))
    change (decodeNode nodes (d.parent (vecCoord (node ν)))).map node.symm = none at noParent
    simp [hk] at noParent

private theorem owner_eq (node : N ≃ Fin nodes) (root ν : N) (id : ℤ)
    (valid : (decodeNode nodes id).isSome) :
    node.symm ((decodeNode nodes id).getD (node root)) = ν ↔ decodeNode nodes id = some (node ν) := by
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp valid
  simp [hk, Equiv.symm_apply_eq]

private theorem parent_eq (node : N ≃ Fin nodes) (ν : N) (p : Option (Fin nodes)) :
    p.map node.symm = some ν ↔ p = some (node ν) := by
  cases p <;> simp [Equiv.symm_apply_eq]

/-- The assembled input sums the decoded leaves and child fronts at the paper node. -/
theorem decoded_nodeInput (T : Breakdown.CertCell.Certificate.SignedTree A B)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : A ⊕ B ≃ Fin width) (d : AssemblyTables nodes leaves cols width)
    (h : ValidTopology (node T.root) d) (ν : T.Node) (i j : A ⊕ B) :
    ((assemble nodes leaves cols width).eval d.assembleArgs).get .here
      (formCoord (node ν) (coord i) (coord j)) =
        (withAssemblyTables T node leaf col coord d).nodeInput ν i j := by
  classical
  let _ : Fintype T.Leaf := T.leafFintype
  let _ : Fintype T.Node := T.nodeFintype
  let U := withAssemblyTables T node leaf col coord d
  have leafAt (l : Fin leaves) :
      node.symm ((decodeNode nodes (d.leafOwner (vecCoord l))).getD (node T.root)) = ν ↔
        decodeNode nodes (d.leafOwner (vecCoord l)) = some (node ν) :=
    owner_eq node T.root ν _ (h.leaf_valid l)
  rw [assemble_input]
  change _ = U.nodeInput ν i j
  simp only [Breakdown.CertCell.Certificate.SignedTree.nodeInput, Matrix.add_apply, Matrix.sum_apply,
    Finset.sum_filter, Matrix.ite_apply]
  dsimp only [U, withAssemblyTables]
  simp only [leafAt, parent_eq, decodeFront, Matrix.zero_apply]
  congr 1
  · exact (leaf.sum_comp (fun l => if decodeNode nodes (d.leafOwner (vecCoord l)) = some (node ν)
        then d.leaf (formCoord l (coord i) (coord j)) else (0 : ℝ))).symm
  · exact (node.sum_comp (fun μ => if decodeNode nodes (d.parent (vecCoord μ)) = some (node ν)
        then d.front (formCoord μ (coord i) (coord j)) else (0 : ℝ))).symm

/-- The negative columns use the very same owner IDs as the topology check. -/
theorem decoded_nodeColumns (T : Breakdown.CertCell.Certificate.SignedTree A B)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols)
    (coord : A ⊕ B ≃ Fin width) (d : AssemblyTables nodes leaves cols width)
    (h : ValidTopology (node T.root) d) (ν : T.Node) (i : A ⊕ B) (c : T.Column) :
    ((assemble nodes leaves cols width).eval d.assembleArgs).get (.next .here)
      (formCoord (node ν) (coord i) (col c)) =
        (withAssemblyTables T node leaf col coord d).nodeColumns ν i c := by
  classical
  rw [assemble_column]
  simp only [Breakdown.CertCell.Certificate.SignedTree.nodeColumns, withAssemblyTables,
    owner_eq node T.root ν _ (h.column_valid (col c))]

end
end AlpogeBuckmaster.Translation.SignedTree
