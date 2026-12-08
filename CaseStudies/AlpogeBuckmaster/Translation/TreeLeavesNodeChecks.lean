import Translation.TreeLeavesRealNode
import Translation.ComplexEnclosureTree
import Translation.TreeLeavesConditions

namespace AlpogeBuckmaster.Translation.SignedTree
open NumericalCertificates RealNode Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {T : TreeEntry D R} {rows : Fin D.mesh.count → Nat} {total width nulls : Nat}

attribute [local irreducible] RealNode.Checks

/-- Each node supplies either a real or a complex enclosure. Its local matrix dimensions may vary. -/
inductive NodeChoice (width cols : Nat) where
  | real {pos : Nat} (data : RealNode.NodeTables width pos cols)
  | complex {n pos neg : Nat} (data : ComplexNode.EnclosureTables n pos neg width)
      (placeRe placeIm : Tensor (Flags neg))

/-- Run the chosen node tests with inputs read from the common tree tables. -/
def LeafTables.nodeChecks (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (node : T.Node ≃ Fin nodes)
    (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) (front : Tensor (Forms nodes width))
    (pivots : Tensor (PivotFlags nodes width)) (slack : Tensor (Mat nodes width))
    (ν : T.Node) : NodeChoice width cols → Prop
  | .real b => RealNode.Checks (d.realNodeTables e node leaf col front pivots slack ν b)
  | .complex b p q => ComplexNode.EnclosureChecks (T.tree (decodeFront node e.coord front)) ν
      (d.complexNodeTables e node leaf col front pivots slack ν b) e.coord node col p q

theorem LeafTables.nodeEnclosure_of_checks (d : LeafTables R rows total width nulls)
    (e : LeafLayout T rows total width nulls) (h : d.Matches e) (node : T.Node ≃ Fin nodes)
    (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) (front : Tensor (Forms nodes width))
    (pivots : Tensor (PivotFlags nodes width)) (slack : Tensor (Mat nodes width))
    (ν : T.Node) (b : NodeChoice width cols)
    (owns : ∀ i, i ∈ T.pivots ν ↔ pivots (pairCoord (node ν) (e.coord i)) ≠ 0)
    (slackAt : ∀ i, T.slack ν i = slack (pairCoord (node ν) (e.coord i)))
    (checks : d.nodeChecks e node leaf col front pivots slack ν b) :
    letI := T.slavedFintype
    letI := T.freeFintype
    Certificate.PassesNodeEnclosure (T.tree (decodeFront node e.coord front)) ν := by
  cases b with
  | real data =>
    simp only [LeafTables.nodeChecks] at checks
    exact d.passesNodeEnclosure_of_realChecks e h node leaf col front pivots slack ν data owns slackAt checks
  | complex data p q =>
    simp only [LeafTables.nodeChecks] at checks
    exact d.passesNodeEnclosure_of_complexChecks e h node leaf col front pivots slack ν data p q owns slackAt checks

/-- Verify the paper's tree conditions when each node may choose its enclosure independently. -/
theorem treeConditions_of_nodeChecks (T : TreeEntry D R)
    (node : T.Node ≃ Fin nodes) (leaf : T.Leaf ≃ Fin leaves) (col : T.Column ≃ Fin cols) :
    let a := @Fintype.card T.Slaved T.slavedFintype
    let b := @Fintype.card T.Free T.freeFintype
    ∀ (d : LeafTables R rows total (a+b) nulls) (e : LeafLayout T rows total (a+b) nulls),
      d.Matches e → ∀ (front : Tensor (Forms nodes (a+b))) (pivots : Tensor (PivotFlags nodes (a+b)))
        (slack : Tensor (Mat nodes (a+b))) (choose : T.Node → NodeChoice (a+b) cols),
      (∀ ν i, i ∈ T.pivots ν ↔ pivots (pairCoord (node ν) (e.coord i)) ≠ 0) →
      (∀ ν i, T.slack ν i = slack (pairCoord (node ν) (e.coord i))) →
      (let tables := treeEntryAssemblyTables T node leaf col e.coord (d.forms e leaf) front
       allPositive [[nodes],[leaves],[cols]] ((topology nodes leaves cols (node T.root)).eval tables.topologyArgs) ∧
         PieceOwnerChecks leaf tables.leafOwner) →
      PivotChecks a b cols (node T.root) pivots slack front →
      (∀ ν, d.nodeChecks e node leaf col front pivots slack ν (choose ν)) →
      TreeConditionsGiven D R T := by
  intro a b d e h front pivots slack choose own slackAt topologyChecks pivotChecks nodeChecks
  apply treeConditions_of_checks T node leaf col e.coord (d.forms e leaf) front pivots slack
    own slackAt topologyChecks pivotChecks
  intro ν
  exact d.nodeEnclosure_of_checks e h node leaf col front pivots slack ν (choose ν) (own ν) (slackAt ν) (nodeChecks ν)

end
end AlpogeBuckmaster.Translation.SignedTree
