import Translation.TreeCandidateTopologyProgram
import Translation.TreeCandidateIntVector
import Translation.TreeCandidatePack

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree Breakdown.CertCell
open private partners swapParts from Translation.TreeLeavesConditions
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

private def swapLeaf {s : Layout R} : LeafIndex R s.parts s.nulls → LeafIndex R s.parts s.nulls
  | .inl (.inl (some ⟨K,p,q⟩)) => .inl (.inl (some ⟨K,q,p⟩))
  | l => l

def packedTopology (s : Layout R) (c : Packed.Codes s) (view : Values P (Packed.Data s c)) :
    TopologyPrograms P s.nodes s.leaves s.columns s.slaved s.free where
  parent := view.pipeMaps (Packed.parentMap s c)
  leafOwner := view.pipeMaps (Packed.leafOwnerMap s c)
  columnOwner := view.pipeMaps (Packed.columnOwnerMap s c)
  partner := view.pipeMaps (Packed.intVector (fun i => (s.leaf (swapLeaf (s := s) (s.leaf.symm i))).val))
  pivot := view.pipeMaps (Packed.pivotMap s c)
  slack := view.pipeMaps (Packed.slackMap s c)
  front := view.pipeMaps (Packed.frontMap s c)

theorem packedTopology_of_pass (s : Layout R) (c : Packed.Codes s) (view : Values P (Packed.Data s c))
    (w : Tensor P) (pass : ((packedTopology s c view).topologyCheck s.root).Mem w (tests (fun _ => 0) 1)) :
    let d := Packed.tables s c (read view w)
    allPositive [[s.nodes],[s.leaves],[s.columns]]
      ((topology s.nodes s.leaves s.columns s.root).eval (assemblyTables s d).topologyArgs) := by
  have h := (packedTopology s c view).topology_of_pass s.root w (fun _ => 0) 1 pass
  simp only [packedTopology,read_pipeMaps] at h
  exact h

theorem packedPieceOwners_of_pass (s : Layout R) (c : Packed.Codes s) (view : Values P (Packed.Data s c))
    (w : Tensor P) (pass : (packedTopology s c view).pieceCheck.Mem w (tests (fun _ => 0) 1)) :
    let d := Packed.tables s c (read view w)
    PieceOwnerChecks (T := decode s d) s.leaf d.leafOwner := by
  let d := Packed.tables s c (read view w)
  intro d'
  have partner : read (packedTopology s c view).partner w = partners (T := decode s d) s.leaf := by
    rw [packedTopology,read_pipeMaps]
    change ((Packed.intVector _).eval (.cons (read view w) .nil)).get .here = _
    rw [Packed.intVector_read]
    funext o
    have same (l : LeafIndex R s.parts s.nulls) :
        swapLeaf (s := s) l = swapParts (T := decode s d) l := by
      rcases l with ((a|b)|j)
      · rcases a with (_|⟨K,p,q⟩) <;> rfl
      · rcases b with ⟨p,b⟩
        rfl
      · rfl
    exact congrArg (fun l => ((s.leaf l).val : ℤ)) (same (s.leaf.symm (o 0)))
  have hp := (packedTopology s c view).piece_of_pass w (fun _ => 0) 1 pass
  rw [partner] at hp
  simp only [packedTopology,read_pipeMaps] at hp
  exact hp

theorem packedPivots_of_pass (s : Layout R) (c : Packed.Codes s) (view : Values P (Packed.Data s c))
    (w : Tensor P)
    (pass : ∀ x ε, 0 < ε → ((packedTopology s c view).pivotCheck s.root).Mem w (tests x ε)) :
    let d := Packed.tables s c (read view w)
    PivotChecks s.slaved s.free s.columns s.root d.pivots d.slack d.front := by
  intro d x ε hε
  have h := (packedTopology s c view).pivot_of_pass s.root w x ε (pass x ε hε)
  simp only [packedTopology,read_pipeMaps] at h
  exact h

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
