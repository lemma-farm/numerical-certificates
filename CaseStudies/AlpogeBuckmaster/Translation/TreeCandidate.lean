import Translation.TreeCandidateData
import Translation.TreeLeavesNodeChecks

namespace AlpogeBuckmaster.Translation.TreeCandidate
open NumericalCertificates RealNode SignedTree Breakdown.CertCell
open private encodeParent from Translation.TreeLeavesIndices
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- The matrices for assembly retain the original zero-based owner and
parent IDs, including the distinguished negative root marker. -/
def assemblyTables (s : Layout R) (d : Tables s) : AssemblyTables s.nodes s.leaves s.columns s.width where
  leafOwner := d.leafOwner
  leaf := (leafTables s d).forms (leafLayout s d) s.leaf
  parent := d.parent
  front := d.front
  columnOwner := d.columnOwner
  column := d.columns

private theorem vec_eta (u : Coord [m]) : vecCoord (u 0) = u := by
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private theorem pair_eta (u : Coord [m,n]) : pairCoord (u 0) (u 1) = u := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (fun j => Fin.elim0 j)) i

private theorem leafNode_eq (s : Layout R) (d : Tables s) (l : (decode s d).Leaf) :
    (decode s d).leafNode l = owner s d l := by
  rcases l with ((p|q)|j)
  · rcases p with (_|⟨K,i,j⟩) <;> rfl
  · rcases q with ⟨p,b⟩
    rfl
  · rfl

private theorem owner_id (root : Fin nodes) (id : ℤ) (ok : (decodeNode nodes id).isSome) :
    (((decodeNode nodes id).getD root).val : ℤ) = id := by
  obtain ⟨node, hn⟩ := Option.isSome_iff_exists.mp ok
  rw [hn]
  exact ((decodeNode_eq_some _ _).mp hn).symm

private theorem parent_id (s : Layout R) (d : Tables s) (ok : ValidTopology s.root (assemblyTables s d))
    (i : Fin s.nodes) :
    encodeParent (Equiv.refl _) ((decode s d).parent i) = d.parent (vecCoord i) := by
  change encodeParent (Equiv.refl _) (decodeNode s.nodes (d.parent (vecCoord i))) = _
  by_cases hi : i = s.root
  · have rawRoot : d.parent (vecCoord s.root) = -1 := ok.root_id
    rw [hi,rawRoot]
    simp [encodeParent,decodeNode]
  · obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp (ok.parent_valid i hi)
    change decodeNode s.nodes (d.parent (vecCoord i)) = some p at hp
    rw [hp]
    exact ((decodeNode_eq_some _ _).mp hp).symm

/-- Passing the topology test makes the canonical encoding of the decoded
tree equal to the original assembly inputs. In particular, invalid IDs read
by an unchecked candidate cannot be hidden by the owner's fallback value. -/
theorem assembly_eq (s : Layout R) (d : Tables s) (ok : ValidTopology s.root (assemblyTables s d)) :
    treeEntryAssemblyTables (decode s d) (Equiv.refl _) s.leaf (Equiv.refl _) (leafLayout s d).coord
      ((leafTables s d).forms (leafLayout s d) s.leaf) d.front = assemblyTables s d := by
  unfold treeEntryAssemblyTables assemblyTables
  rw [AssemblyTables.mk.injEq]
  refine ⟨?_,rfl,?_,rfl,?_,?_⟩
  · funext u
    change Coord [s.leaves] at u
    change (((decode s d).leafNode (s.leaf.symm (u 0))).val : ℤ) = d.leafOwner u
    erw [leafNode_eq]
    unfold owner
    erw [s.leaf.apply_symm_apply (u 0), vec_eta u]
    have h : (decodeNode s.nodes (d.leafOwner (vecCoord (u 0)))).isSome := ok.leaf_valid (u 0)
    exact owner_id s.root _ ((vec_eta u) ▸ h)
  · funext u
    change encodeParent (Equiv.refl _) ((decode s d).parent (u 0)) = d.parent u
    exact (parent_id s d ok (u 0)).trans (congrArg d.parent (vec_eta u))
  · funext u
    change Coord [s.columns] at u
    change ((columnOwner s d (u 0)).val : ℤ) = d.columnOwner u
    unfold columnOwner
    erw [vec_eta u]
    have h : (decodeNode s.nodes (d.columnOwner (vecCoord (u 0)))).isSome := ok.column_valid (u 0)
    exact owner_id s.root _ ((vec_eta u) ▸ h)
  · funext u
    change Coord [s.width,s.columns] at u
    change d.columns (pairCoord (finSumFinEquiv (finSumFinEquiv.symm (u 0))) (u 1)) = d.columns u
    erw [Equiv.apply_symm_apply,pair_eta]

/-- The topology, piece-owner, pivot and selected node tests all use the
same finite tables that define the concrete entry. -/
structure Checks (s : Layout R) (d : Tables s) (choose : Fin s.nodes → NodeChoice s.width s.columns) : Prop where
  topology : allPositive [[s.nodes],[s.leaves],[s.columns]]
    ((topology s.nodes s.leaves s.columns s.root).eval (assemblyTables s d).topologyArgs)
  pieceOwners : PieceOwnerChecks (T := decode s d) s.leaf d.leafOwner
  pivots : PivotChecks s.slaved s.free s.columns s.root d.pivots d.slack d.front
  nodes : ∀ ν, (leafTables s d).nodeChecks (leafLayout s d) (Equiv.refl _) s.leaf (Equiv.refl _)
    d.front d.pivots d.slack ν (choose ν)

theorem conditions_of_checks (s : Layout R) (d : Tables s) (choose : Fin s.nodes → NodeChoice s.width s.columns)
    (checks : TreeCandidate.Checks s d choose) : TreeConditionsGiven D R (decode s d) := by
  have ok := (topology_iff s.root (assemblyTables s d)).mp checks.topology
  have same := assembly_eq s d ok
  have build := treeConditions_of_nodeChecks (decode s d) (Equiv.refl (Fin s.nodes)) s.leaf (Equiv.refl (Fin s.columns))
    (rows := s.rows) (total := s.embeddingRows) (nulls := s.nulls)
  have cardSlaved : @Fintype.card (decode s d).Slaved (decode s d).slavedFintype = s.slaved := Fintype.card_fin _
  have cardFree : @Fintype.card (decode s d).Free (decode s d).freeFintype = s.free := Fintype.card_fin _
  dsimp only at build
  erw [cardSlaved,cardFree] at build
  refine build (leafTables s d) (leafLayout s d) (leafTables_matches s d) d.front d.pivots d.slack choose
    ?_ (fun _ _ => rfl) ?_ checks.pivots checks.nodes
  · intro ν i
    change Fin s.nodes at ν
    change Fin s.slaved ⊕ Fin s.free at i
    change i ∈ Finset.univ.filter (fun j => d.pivots (pairCoord ν (finSumFinEquiv j)) ≠ 0) ↔
      d.pivots (pairCoord ν (finSumFinEquiv i)) ≠ 0
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  · erw [same]
    exact ⟨checks.topology,checks.pieceOwners⟩

end
end AlpogeBuckmaster.Translation.TreeCandidate
