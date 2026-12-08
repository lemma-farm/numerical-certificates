import Translation.TreeLeaves
import Translation.ComplexEnclosure

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {T : TreeEntry D R} {rows : Fin D.mesh.count → Nat} {total width nulls : Nat}
variable {n pos neg nodes leaves cols : Nat}

/-- Read the tree inputs of the complex enclosure from the shared assembly and pivot tables. -/
def LeafTables.complexNodeTables (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (node : T.Node ≃ Fin nodes)
    (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) (front : Tensor (Forms nodes width))
    (pivots : Tensor (PivotFlags nodes width)) (slack : Tensor (Mat nodes width))
    (ν : T.Node) (b : EnclosureTables n pos neg width) : EnclosureTables n pos neg width :=
  let tables := treeEntryAssemblyTables T node leaf col e.coord (d.forms e leaf) front
  let input := ((assemble nodes leaves cols width).eval tables.assembleArgs).get
    (a := Forms nodes width) .here
  { b with
    assembled := fun o => input (formCoord (node ν) (o 0) (o 1))
    front := fun o => front (formCoord (node ν) (o 0) (o 1))
    treePivot := fun o => pivots (pairCoord (node ν) (o 0))
    treeSlack := fun o => slack (pairCoord (node ν) (o 0)) }

/-- The complex checks on the assembled data certify the corresponding paper tree node. -/
theorem LeafTables.passesNodeEnclosure_of_complexChecks (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (node : T.Node ≃ Fin nodes)
    (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) (front : Tensor (Forms nodes width))
    (pivots : Tensor (PivotFlags nodes width)) (slack : Tensor (Mat nodes width))
    (ν : T.Node) (b : EnclosureTables n pos neg width) (placeRe placeIm : Tensor (Flags neg))
    (owns : ∀ i, i ∈ T.pivots ν ↔ pivots (pairCoord (node ν) (e.coord i)) ≠ 0)
    (slackAt : ∀ i, T.slack ν i = slack (pairCoord (node ν) (e.coord i)))
    (checks : EnclosureChecks (T.tree (decodeFront node e.coord front)) ν
      (d.complexNodeTables e node leaf col front pivots slack ν b) e.coord node col placeRe placeIm) :
    letI := T.slavedFintype
    letI := T.freeFintype
    Certificate.PassesNodeEnclosure (T.tree (decodeFront node e.coord front)) ν := by
  let _ : Fintype T.Slaved := T.slavedFintype
  let _ : Fintype T.Free := T.freeFintype
  let q := d.complexNodeTables e node leaf col front pivots slack ν b
  refine Or.inr ⟨q.decode e.coord, decodeFormError (Equiv.refl _) q.row.E,
    decodeFormError (Equiv.refl _) q.row.F, ?_⟩
  exact passesComplexNodeEnclosure (T.tree (decodeFront node e.coord front)) ν q e.coord node col
    placeRe placeIm (d.nodeInput_at e h node leaf col front ν) (fun _ _ => rfl) owns slackAt checks

end
end AlpogeBuckmaster.Translation.SignedTree
