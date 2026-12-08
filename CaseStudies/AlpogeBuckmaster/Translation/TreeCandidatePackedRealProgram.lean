import Translation.TreeCandidateLeafProgram
import Translation.TreeCandidateRealProgram

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree Breakdown.CertCell
open private realNode from Translation.TreeCandidatePack
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {s : Layout R} {c : Packed.Codes s}

def LeafSources.realPrograms (a : LeafSources s c P) (ν : Fin s.nodes) (pos : ℕ) :
    RealPrograms P s.width pos s.columns :=
  let offset := Packed.nodeOffset (Packed.sharedFields s) s.width (Packed.NodeCodes.shape ∘ c.node) ν
  let atField := Packed.fieldOffset offset ((Packed.NodeShape.real pos).fields s.width)
  { input := a.tree.pipeMaps (Packed.realMatrix (atField 0))
    base := a.tree.pipeMaps (Packed.realMatrix (atField 1))
    E := a.tree.pipeMaps (Packed.realMatrix (atField 2))
    F := a.tree.pipeMaps (Packed.realMatrix (atField 3))
    pivotValue := a.tree.pipeMaps (Packed.realVector (atField 4))
    weight := a.tree.pipeMaps (Packed.realVector (atField 5))
    radius := a.tree.pipeMaps (Packed.realVector (atField 6))
    plusCols := a.tree.pipeMaps (Packed.realMatrix (atField 7))
    assembled := a.assembledInput ν
    front := a.nodeFront ν
    pivots := a.nodePivot ν
    treeSlack := a.nodeSlack ν
    minusCols := a.nodeColumns ν }

attribute [local irreducible] RealNode.Checks Region.Mem

set_option maxHeartbeats 650000 in
theorem LeafSources.realNodeChecks_of_pass (a : LeafSources s c P) (w : Tensor P) (h : a.Agreement w)
    (ok : ValidTopology s.root (assemblyTables s (a.decoded w))) (ν : Fin s.nodes) (pos : ℕ)
    (code : c.node ν = .real pos)
    (pass : ∀ x ε, 0 < ε → (a.realPrograms ν pos).region.Mem w (tests x ε)) :
    (leafTables s (a.decoded w)).nodeChecks (leafLayout s (a.decoded w)) (Equiv.refl (Fin s.nodes)) s.leaf
      (Equiv.refl (Fin s.columns))
      (a.decoded w).front (a.decoded w).pivots (a.decoded w).slack ν
      (Packed.choices s c (read a.tree w) ν) := by
  let p := a.realPrograms ν pos
  have hp : RealNode.Checks (p.decode w) := RealPrograms.checks_of_pass p w pass
  unfold Packed.choices
  rw [code]
  simp only [LeafTables.nodeChecks]
  have heq :
      p.decode w =
        (leafTables s (a.decoded w)).realNodeTables (leafLayout s (a.decoded w)) (Equiv.refl (Fin s.nodes)) s.leaf
          (Equiv.refl (Fin s.columns))
          (a.decoded w).front (a.decoded w).pivots (a.decoded w).slack ν
          (realNode (read a.tree w)
            (Packed.nodeOffset (Packed.sharedFields s) s.width (Packed.NodeCodes.shape ∘ c.node) ν) pos) := by
    simp only [p, RealPrograms.decode, LeafSources.realPrograms, LeafTables.realNodeTables,
      read_pipeMaps,a.assembledInput_read w h ok,a.nodeColumns_read w h ok,
      a.nodeFront_read,a.nodePivot_read,a.nodeSlack_read]
    rfl
  rw [heq] at hp
  exact hp

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
