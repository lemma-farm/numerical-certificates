import Translation.TreeCandidateStaticCompiler
import Translation.TreeCandidateCertificate

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates SignedTree Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Program
open private swapLeaf from Translation.TreeCandidatePackedTopology
open private Compiler.forms Compiler.leafValue Compiler.assemble Compiler.nodeRegion Compiler.realProgram Compiler.complexProgram
  Compiler.assembledInput Compiler.nodeColumns from Translation.TreeCandidateStaticCompiler
open private leafValue from Translation.TreeCandidateLeafProgram
noncomputable section

def Compiler.ofPaper {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    (s : Layout R) (c : Packed.Codes s) : Compiler where
  cells := D.mesh.count
  slaved := s.slaved
  free := s.free
  nodes := s.nodes
  root := s.root
  columns := s.columns
  nulls := s.nulls
  parts := s.parts
  credits := R.creditCount
  leaves := s.leaves
  leafAt := s.leaf.symm
  partner i := (s.leaf (swapLeaf (s := s) (s.leaf.symm i))).val
  rows := s.rows
  embeddingRows := s.embeddingRows
  cellAddress K i := (s.embeddingRow ⟨K, (s.cellRow K).symm i⟩).val
  creditRows j := (R.creditPatch j).dataCount
  creditAddress j i := (s.embeddingRow ⟨R.creditOwner j i, .inl (.inl (R.creditCoord j i))⟩).val
  part K i := (s.partOf K (s.cellRow K ((s.cellRow K).symm i))).val
  parent := c.parent
  leafOwner := c.leafOwner
  columnOwner := c.columnOwner
  pivots := c.pivots
  node := c.node

def Compiler.Sources.ofPaper {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
    {s : Layout R} {c : Packed.Codes s} (a : LeafSources s c P) :
    Compiler.Sources (Compiler.ofPaper s c) P :=
  ⟨a.tree, a.cell, a.credit⟩

section PaperCompiler
variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}
variable {s : Layout R} {c : Packed.Codes s} (a : LeafSources s c P)

private theorem ofPaper_topology :
    Compiler.topology (Compiler.Sources.ofPaper a) = packedTopology s c a.tree := rfl

private theorem ofPaper_forms :
    Compiler.forms (Compiler.Sources.ofPaper a) = a.forms := by
  unfold Compiler.forms LeafSources.forms
  apply congrArg (stackForms (P := P) (leaves := s.leaves) (width := s.width))
  funext i
  change Compiler.leafValue (Compiler.Sources.ofPaper a) (s.leaf.symm i) = leafValue a (s.leaf.symm i)
  generalize s.leaf.symm i = index
  rcases index with ((piece | null) | credit)
  · rcases piece with _ | ⟨K, p, q⟩ <;> rfl
  · rcases null with ⟨j, b⟩
    rfl
  · rfl

private theorem ofPaper_assemble :
    Compiler.assemble (Compiler.Sources.ofPaper a) = a.assemble := by
  unfold Compiler.assemble LeafSources.assemble
  rw [ofPaper_forms, ofPaper_topology]
  rfl

set_option maxHeartbeats 450000 in
private theorem ofPaper_nodeRegion (ν : Fin s.nodes) :
    Compiler.nodeRegion (Compiler.Sources.ofPaper a) ν = a.nodeRegion ν := by
  unfold Compiler.nodeRegion LeafSources.nodeRegion
  change (match c.node ν with
    | .real pos => (Compiler.realProgram (Compiler.Sources.ofPaper a) ν pos).region
    | .complex _ pos _ codes => ((Compiler.complexProgram (Compiler.Sources.ofPaper a) ν (pos := pos) codes).region ν.val)) = _
  cases kind : c.node ν with
  | real pos =>
    apply congrArg RealPrograms.region
    unfold Compiler.realProgram LeafSources.realPrograms
    simp only [Compiler.assembledInput, Compiler.nodeColumns, LeafSources.assembledInput,
      LeafSources.nodeColumns, ofPaper_assemble]
    rfl
  | complex rows pos neg codes =>
    apply congrArg (fun b : ComplexNode.ComplexPrograms P rows pos neg s.width s.columns => b.region ν.val)
    unfold Compiler.complexProgram LeafSources.complexProgram Packed.complexPrograms
    simp only [Compiler.assembledInput, LeafSources.assembledInput, ofPaper_assemble]
    rfl

theorem Compiler.Sources.ofPaper_certificate :
    (Compiler.Sources.ofPaper a).certificate = a.treeCertificate := by
  unfold Compiler.Sources.certificate LeafSources.treeCertificate LeafSources.regions
  rw [ofPaper_topology, show Compiler.nodeRegion (Compiler.Sources.ofPaper a) = a.nodeRegion from
    funext (ofPaper_nodeRegion a)]
  rfl

end PaperCompiler

theorem Compiler.Sources.certificate_heq {s t : Compiler} (shape : s = t)
    {a : Compiler.Sources s P} {b : Compiler.Sources t P}
    (tree : HEq a.tree b.tree) (cell : HEq a.cell b.cell) (credit : HEq a.credit b.credit) :
    HEq a.certificate b.certificate := by
  subst t
  cases a with
  | mk aTree aCell aCredit =>
    cases b with
    | mk bTree bCell bCredit =>
      have ht : aTree = bTree := eq_of_heq tree
      have hc : aCell = bCell := eq_of_heq cell
      have hr : aCredit = bCredit := eq_of_heq credit
      subst bTree
      subst bCell
      subst bCredit
      rfl

end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
