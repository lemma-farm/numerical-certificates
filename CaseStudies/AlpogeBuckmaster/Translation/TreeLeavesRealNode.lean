import Translation.TreeLeaves
import Translation.RealNode

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {T : TreeEntry D R} {rows : Fin D.mesh.count → Nat} {total width nulls : Nat}

attribute [local irreducible] Checks

/-- Supply the real-node residuals with the common tree data at this node. -/
def LeafTables.realNodeTables (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (node : T.Node ≃ Fin nodes)
    (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) (front : Tensor (Forms nodes width))
    (pivots : Tensor (PivotFlags nodes width)) (slack : Tensor (Mat nodes width))
    (ν : T.Node) (b : NodeTables width pos cols) : NodeTables width pos cols :=
  let tables := treeEntryAssemblyTables T node leaf col e.coord (d.forms e leaf) front
  let assembled := (assemble nodes leaves cols width).eval tables.assembleArgs
  let input := assembled.get (a := Forms nodes width) .here
  let negative := assembled.get (a := ⟨.real, [nodes,width,cols]⟩) (.next .here)
  { b with
    assembled := fun o => input (formCoord (node ν) (o 0) (o 1))
    front := fun o => front (formCoord (node ν) (o 0) (o 1))
    pivots := fun o => pivots (pairCoord (node ν) (o 0))
    treeSlack := fun o => slack (pairCoord (node ν) (o 0))
    minusCols := fun o => negative (formCoord (node ν) (o 0) (o 1)) }

/-- Passing the real residuals on the assembled tables certifies the concrete paper node. -/
theorem LeafTables.passesNodeEnclosure_of_realChecks (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (node : T.Node ≃ Fin nodes)
    (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) (front : Tensor (Forms nodes width))
    (pivots : Tensor (PivotFlags nodes width)) (slack : Tensor (Mat nodes width))
    (ν : T.Node) (b : NodeTables width pos cols)
    (owns : ∀ i, i ∈ T.pivots ν ↔ pivots (pairCoord (node ν) (e.coord i)) ≠ 0)
    (slackAt : ∀ i, T.slack ν i = slack (pairCoord (node ν) (e.coord i)))
    (checks : Checks (d.realNodeTables e node leaf col front pivots slack ν b)) :
    letI := T.slavedFintype
    letI := T.freeFintype
    Certificate.PassesNodeEnclosure (T.tree (decodeFront node e.coord front)) ν := by
  let _ : Fintype T.Slaved := T.slavedFintype
  let _ : Fintype T.Free := T.freeFintype
  let q := d.realNodeTables e node leaf col front pivots slack ν b
  refine Or.inl ⟨q.decode e.coord, decodeMatrix e.coord q.E, decodeMatrix e.coord q.F, ?_⟩
  refine passesRealNodeEnclosure (T.tree (decodeFront node e.coord front)) ν q e.coord col
    ?_ (fun _ _ => rfl) owns (fun i => (slackAt i).symm) ?_ checks
  · exact d.nodeInput_at e h node leaf col front ν
  · exact treeEntry_assemble_nodeColumns T node leaf col e.coord (d.forms e leaf) front ν

end
end AlpogeBuckmaster.Translation.SignedTree
