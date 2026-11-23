import Translation.TreeCandidatePackedComplex
import Translation.TreeCandidateLeafProgram

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree Breakdown.CertCell
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {s : Layout R} {c : Packed.Codes s}

/-- Each complex node uses the same source of assembled leaves, fronts,
pivots and slack as the signed tree. -/
def LeafSources.complexProgram (a : LeafSources s c P) (ν : Fin s.nodes) (codes : Packed.ComplexCodes n neg) :
    ComplexNode.ComplexPrograms P n pos neg s.width s.columns :=
  Packed.complexPrograms s c ν codes a.tree (a.assembledInput ν) (a.nodeFront ν) (a.nodePivot ν) (a.nodeSlack ν)

theorem LeafSources.complexChecks_of_pass (a : LeafSources s c P) (w : Tensor P) (ν : Fin s.nodes)
    (codes : Packed.ComplexCodes n neg) (kind : c.node ν = .complex n pos neg codes)
    (agree : a.Agreement w) (topology : ValidTopology s.root (assemblyTables s (a.decoded w)))
    (pass : ∀ x ε, 0 < ε → ((a.complexProgram (pos := pos) ν codes).region ν.val).Mem w (tests x ε)) :
    let d := a.decoded w
    (leafTables s d).nodeChecks (leafLayout s d) (Equiv.refl _) s.leaf (Equiv.refl _)
      d.front d.pivots d.slack ν (Packed.choices s c (read a.tree w) ν) := by
  have assembled := a.assembledInput_read w agree topology ν
  dsimp only at assembled
  rw [assembly_eq s (a.decoded w) topology] at assembled
  exact Packed.complexChecks_of_pass s c ν codes kind a.tree
    (a.assembledInput ν) (a.nodeFront ν) (a.nodePivot ν) (a.nodeSlack ν) w topology
    assembled (a.nodeFront_read w ν) (a.nodePivot_read w ν) (a.nodeSlack_read w ν) pass

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
