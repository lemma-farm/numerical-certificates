import Translation.CellReductionJoin
import Translation.TreeCandidateLeafComplex
import Translation.TreeCandidatePackedTopology
import Translation.TreeCandidatePackedRealProgram

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates SignedTree Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {s : Layout R} {c : Packed.Codes s}

def LeafSources.nodeRegion (a : LeafSources s c P) (ν : Fin s.nodes) : Region P (Tests s.width) :=
  match c.node ν with
  | .real pos => (a.realPrograms ν pos).region
  | .complex _ pos _ codes => ((a.complexProgram (pos := pos) ν codes).region ν.val)

def LeafSources.regions (a : LeafSources s c P) : List (Region P (Tests s.width)) :=
  (packedTopology s c a.tree).regions s.root ++ (List.finRange s.nodes).map a.nodeRegion

/-- Test the topology and pivots once, and the selected enclosure for every node. -/
def LeafSources.treeCertificate (a : LeafSources s c P) : Certificate P (Tests s.width) :=
  Program.certificate a.regions

attribute [local irreducible] Region.Mem

set_option maxHeartbeats 800000 in
theorem LeafSources.checks_of_witness (a : LeafSources s c P) (w : a.treeCertificate.witness)
    (agree : a.Agreement w.val) : Packed.Checks s c (read a.tree w.val) := by
  let p := packedTopology s c a.tree
  have check (r : Region P (Tests s.width)) (hr : r ∈ a.regions) (x : Fin s.width → ℝ)
      (ε : ℝ) (hε : 0 < ε) : r.Mem w.val (tests x ε) :=
    witness_mem a.regions w r hr x ε hε
  have topologyPass : (p.topologyCheck s.root).Mem w.val (tests (fun _ => 0) 1) :=
    check _ (List.mem_append_left _ (by simp [TopologyPrograms.regions,p])) _ 1 zero_lt_one
  have topologyGood : allPositive [[s.nodes],[s.leaves],[s.columns]]
      ((topology s.nodes s.leaves s.columns s.root).eval (assemblyTables s (a.decoded w.val)).topologyArgs) :=
    packedTopology_of_pass s c a.tree w.val topologyPass
  have ok : ValidTopology s.root (assemblyTables s (a.decoded w.val)) :=
    (topology_iff s.root (assemblyTables s (a.decoded w.val))).mp topologyGood
  have pieces : p.pieceCheck.Mem w.val (tests (fun _ => 0) 1) :=
    check _ (List.mem_append_left _ (by simp [TopologyPrograms.regions,p])) _ 1 zero_lt_one
  refine ⟨topologyGood,packedPieceOwners_of_pass s c a.tree w.val pieces,?_,?_⟩
  · apply packedPivots_of_pass s c a.tree w.val
    intro x ε hε
    exact check _ (List.mem_append_left _ (by simp [TopologyPrograms.regions])) x ε hε
  · intro ν
    have member : a.nodeRegion ν ∈ a.regions :=
      List.mem_append_right _ (List.mem_map.mpr ⟨ν,List.mem_finRange ν,rfl⟩)
    cases kind : c.node ν with
    | real pos =>
      apply a.realNodeChecks_of_pass w.val agree ok ν pos kind
      intro x ε hε
      simpa only [LeafSources.nodeRegion,kind] using check (a.nodeRegion ν) member x ε hε
    | complex n pos neg codes =>
      apply a.complexChecks_of_pass w.val ν codes kind agree ok
      intro x ε hε
      simpa only [LeafSources.nodeRegion,kind] using check (a.nodeRegion ν) member x ε hε

theorem LeafSources.conditions_of_witness (a : LeafSources s c P) (w : a.treeCertificate.witness)
    (agree : a.Agreement w.val) : TreeConditionsGiven D R (Packed.entry s c (read a.tree w.val)) :=
  Packed.conditions_of_checks s c _ (a.checks_of_witness w agree)

/-- The earlier cell certificate and the signed tree read fixed views of the same payload. -/
def LeafSources.withCell (a : LeafSources s c P) (cellView : Values P Q)
    (cell : Certificate Q ts) : Certificate P (CellReduction.JointTests ts (Tests s.width)) :=
  CellReduction.join cellView (CellReduction.identityView P) cell a.treeCertificate

theorem LeafSources.cell_and_tree_of_witness (a : LeafSources s c P) (cellView : Values P Q)
    (cell : Certificate Q ts) (w : (a.withCell cellView cell).witness) (agree : a.Agreement w.val) :
    IncludedAt (read cellView w.val) cell.premise cell.conclusion ∧
      TreeConditionsGiven D R (Packed.entry s c (read a.tree w.val)) := by
  let wCell := CellReduction.firstWitness cellView (CellReduction.identityView P) cell a.treeCertificate w
  let wTree := CellReduction.lastWitness cellView (CellReduction.identityView P) cell a.treeCertificate w
  exact ⟨wCell.property, a.conditions_of_witness wTree agree⟩

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
