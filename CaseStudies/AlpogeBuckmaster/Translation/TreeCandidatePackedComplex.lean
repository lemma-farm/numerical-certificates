import Translation.TreeCandidateComplex
import Translation.TreeCandidatePack

namespace AlpogeBuckmaster.Translation.TreeCandidate.Packed
open NumericalCertificates RealNode ComplexNode SignedTree Breakdown.CertCell
open TreeCandidate.Program (Values read read_pipeMaps tests)
open private complexNode from Translation.TreeCandidatePack
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

private def complexOffset (s : Layout R) (c : Codes s) (ν : Fin s.nodes) : ℕ :=
  nodeOffset (sharedFields s) s.width (NodeCodes.shape ∘ c.node) ν

/-- The node residuals read exactly the prefix offsets used by the packed
decoder. The assembled and local tree projections come from the common tree. -/
def complexPrograms (s : Layout R) (c : Codes s) (ν : Fin s.nodes) (codes : ComplexCodes n neg)
    (tree : Values P (Data s c))
    (assembled front : Values P (Mat s.width s.width))
    (treePivot : Values P (Flags s.width)) (treeSlack : Values P (Vec s.width)) :
    ComplexPrograms P n pos neg s.width s.columns :=
  let atField := fieldOffset (complexOffset s c ν) ((NodeShape.complex n pos neg).fields s.width)
  { input := tree.pipeMaps (complexMatrix (atField 0))
    base := tree.pipeMaps (complexMatrix (atField 1))
    E := tree.pipeMaps (realMatrix (atField 2))
    F := tree.pipeMaps (realMatrix (atField 3))
    pivotValue := tree.pipeMaps (realVector (atField 4))
    weight := tree.pipeMaps (realVector (atField 5))
    radius := tree.pipeMaps (realVector (atField 6))
    plusCols := tree.pipeMaps (complexMatrix (atField 7))
    minusCols := tree.pipeMaps (complexMatrix (atField 8))
    pivots := tree.pipeMaps (intVector codes.pivots)
    realIndex := tree.pipeMaps (intVector codes.realIndex)
    imagIndex := tree.pipeMaps (intVector codes.imagIndex)
    imagSign := tree.pipeMaps (realVector (atField 9))
    factor := tree.pipeMaps (realScalar (atField 10))
    assembled := assembled
    front := front
    treePivot := treePivot
    treeSlack := treeSlack
    columnOwner := tree.pipeMaps (columnOwnerMap s c)
    columns := tree.pipeMaps (columnsMap s c)
    placeRe := tree.pipeMaps (intVector codes.placeRe)
    placeIm := tree.pipeMaps (intVector codes.placeIm) }

private theorem complexPrograms_decode (s : Layout R) (c : Codes s) (ν : Fin s.nodes)
    (codes : ComplexCodes n neg) (tree : Values P (Data s c))
    (assembled front : Values P (Mat s.width s.width))
    (treePivot : Values P (Flags s.width)) (treeSlack : Values P (Vec s.width))
    (w : Tensor P) :
    (complexPrograms (pos := pos) s c ν codes tree assembled front treePivot treeSlack).decode w =
      { complexNode (pos := pos) (vars := s.width) (Program.read tree w) (complexOffset s c ν) codes with
        assembled := Program.read assembled w
        front := Program.read front w
        treePivot := Program.read treePivot w
        treeSlack := Program.read treeSlack w } := by
  simp only [complexPrograms, ComplexPrograms.decode, read_pipeMaps, complexNode]
  rfl

private theorem placement_of_topology (s : Layout R) (d : Tables s)
    (h : ValidTopology s.root (assemblyTables s d)) :
    d.columnOwner = (fun u => ((columnOwner s d (u 0)).val : ℤ)) ∧
      d.columns = (fun u => d.columns (pairCoord
        (finSumFinEquiv (finSumFinEquiv.symm (u 0))) (u 1))) := by
  have same := assembly_eq s d h
  exact ⟨(congrArg AssemblyTables.columnOwner same).symm,
    (congrArg AssemblyTables.column same).symm⟩

/-- Recover the complex branch of the native tree node checks. The assembled,
front, pivot and slack views are those used by the native leaf assembler. -/
theorem complexChecks_of_pass (s : Layout R) (c : Codes s) (ν : Fin s.nodes) (codes : ComplexCodes n neg)
    (kind : c.node ν = .complex n pos neg codes)
    (tree : Values P (Data s c)) (assembled front : Values P (Mat s.width s.width))
    (treePivot : Values P (Flags s.width)) (treeSlack : Values P (Vec s.width)) (w : Tensor P)
    (topology : ValidTopology s.root (assemblyTables s (tables s c (Program.read tree w))))
    (assembled_eq :
      let d := tables s c (Program.read tree w)
      let a := ((assemble s.nodes s.leaves s.columns s.width).eval (assemblyTables s d).assembleArgs).get .here
      Program.read assembled w = fun u => a (formCoord ν (u 0) (u 1)))
    (front_eq : Program.read front w = fun u =>
      (tables s c (Program.read tree w)).front (formCoord ν (u 0) (u 1)))
    (pivot_eq : Program.read treePivot w = fun u =>
      (tables s c (Program.read tree w)).pivots (pairCoord ν (u 0)))
    (slack_eq : Program.read treeSlack w = fun u =>
      (tables s c (Program.read tree w)).slack (pairCoord ν (u 0)))
    (pass : ∀ x ε, 0 < ε →
      ((complexPrograms (pos := pos) s c ν codes tree assembled front treePivot treeSlack).region ν.val).Mem
        w (tests x ε)) :
    let d := tables s c (Program.read tree w)
    (leafTables s d).nodeChecks (leafLayout s d) (Equiv.refl _) s.leaf (Equiv.refl _)
      d.front d.pivots d.slack ν (choices s c (Program.read tree w) ν) := by
  intro d
  let p := complexPrograms (pos := pos) s c ν codes tree assembled front treePivot treeSlack
  let e := leafLayout s d
  let T := (decode s d).tree (decodeFront (Equiv.refl _) e.coord d.front)
  obtain ⟨owners, columns⟩ := placement_of_topology s d topology
  have owner_match : Program.read p.columnOwner w = fun u =>
      ((Equiv.refl (Fin s.nodes) (T.columnNode ((Equiv.refl (Fin s.columns)).symm (u 0)))).val : ℤ) := by
    change Program.read (tree.pipeMaps (columnOwnerMap s c)) w = _
    rw [read_pipeMaps]
    exact owners
  have column_match : Program.read p.columns w = fun u =>
      T.column ((Equiv.refl (Fin s.columns)).symm (u 1)) (e.coord.symm (u 0)) := by
    change Program.read (tree.pipeMaps (columnsMap s c)) w = _
    rw [read_pipeMaps]
    exact columns
  have h := p.checks_of_pass T ν e.coord (Equiv.refl _) (Equiv.refl _) w
    owner_match column_match pass
  have projected_eq :
      p.decode w = (leafTables s d).complexNodeTables e (Equiv.refl _) s.leaf (Equiv.refl _)
        d.front d.pivots d.slack ν (complexNode (pos := pos) (Program.read tree w) (complexOffset s c ν) codes) := by
    rw [complexPrograms_decode]
    simp only [LeafTables.complexNodeTables, e]
    rw [assembly_eq s d topology, assembled_eq, front_eq, pivot_eq, slack_eq]
    rfl
  rw [projected_eq] at h
  simp only [p, complexPrograms, read_pipeMaps] at h
  unfold choices
  rw [kind]
  exact h

end
end AlpogeBuckmaster.Translation.TreeCandidate.Packed
