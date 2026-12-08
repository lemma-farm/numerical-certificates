import Certificate.TreeCandidateTopologyProgram
import Certificate.TreeCandidateRealProgram
import Certificate.TreeCandidateComplex
import Translation.TreeCandidateSlices
import Translation.TreeCandidateStaticPlan

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates RealNode SignedTree
open ComplexNode (CMat CVec)
open CellCalculusRecord (FiniteLayout)
open Program
noncomputable section

/-- All dimensions and integer addresses read by the signed-tree compiler. -/
structure Compiler where
  cells : ℕ
  slaved : ℕ
  free : ℕ
  nodes : ℕ
  root : Fin nodes
  columns : ℕ
  nulls : ℕ
  parts : Fin cells → ℕ
  credits : ℕ
  leaves : ℕ
  leafAt : Fin leaves → Leaf cells parts nulls credits
  partner : Fin leaves → ℤ
  rows : Fin cells → ℕ
  embeddingRows : ℕ
  cellAddress : ∀ K, Fin (rows K) → ℤ
  creditRows : Fin credits → ℕ
  creditAddress : ∀ j, Fin (creditRows j) → ℤ
  part : ∀ K, Fin (rows K) → ℤ
  parent : Fin nodes → ℤ
  leafOwner : Fin leaves → ℤ
  columnOwner : Fin columns → ℤ
  pivots : Fin nodes → Fin (slaved + free) → ℤ
  node : Fin nodes → Packed.NodeCodes

namespace Compiler

abbrev width (s : Compiler) := s.slaved + s.free

def sharedFields (s : Compiler) : List ℕ :=
  Packed.treeFields s.embeddingRows s.slaved s.free s.nulls s.nodes s.columns

def size (s : Compiler) : ℕ :=
  Packed.size s.sharedFields s.width (Packed.NodeCodes.shape ∘ s.node)

abbrev Data (s : Compiler) := CVec s.size

structure Sources (s : Compiler) (P : TensorTy) where
  tree : Values P s.Data
  cell : ∀ K, Values P (CMat (s.rows K) (s.rows K))
  credit : ∀ j, Values P (CMat (s.creditRows j) (s.creditRows j))

variable {s : Compiler} (a : Sources s P)

private def embedding : Values P (CMat s.embeddingRows s.width) :=
  a.tree.pipeMaps (Packed.complexMatrix (Packed.fieldOffset 0 s.sharedFields 0))

private def global : Values P (Mat s.width s.width) :=
  a.tree.pipeMaps (Packed.realMatrix (Packed.fieldOffset 0 s.sharedFields 1))

private def null : Values P (Forms s.nulls s.width) :=
  a.tree.pipeMaps (Packed.realForms (Packed.fieldOffset 0 s.sharedFields 2))

private def columnsView : Values P (Mat s.width s.columns) :=
  a.tree.pipeMaps (Packed.realMatrix (Packed.fieldOffset 0 s.sharedFields 5))

def topology : TopologyPrograms P s.nodes s.leaves s.columns s.slaved s.free where
  parent := a.tree.pipeMaps (Packed.intVector s.parent)
  leafOwner := a.tree.pipeMaps (Packed.intVector s.leafOwner)
  columnOwner := a.tree.pipeMaps (Packed.intVector s.columnOwner)
  partner := a.tree.pipeMaps (Packed.intVector s.partner)
  pivot := a.tree.pipeMaps (Packed.intMatrix s.pivots)
  slack := a.tree.pipeMaps (Packed.realMatrix (Packed.fieldOffset 0 s.sharedFields 4))
  front := a.tree.pipeMaps (Packed.realForms (Packed.fieldOffset 0 s.sharedFields 6))

private def cellEmbed (K : Fin s.cells) : Values P (CMat (s.rows K) s.width) :=
  let addr := a.tree.pipeMaps (Packed.intVector (s.cellAddress K))
  (addr.pairMaps (embedding a)).pipeMaps (gatherRows (s.rows K) s.embeddingRows s.width)

private def creditEmbed (j : Fin s.credits) : Values P (CMat (s.creditRows j) s.width) :=
  let addr := a.tree.pipeMaps (Packed.intVector (s.creditAddress j))
  (addr.pairMaps (embedding a)).pipeMaps (gatherRows (s.creditRows j) s.embeddingRows s.width)

private def piece (K : Fin s.cells) (p q : Fin (s.parts K)) : Values P (CMat (s.rows K) (s.rows K)) :=
  let part := a.tree.pipeMaps (Packed.intVector (s.part K))
  (part.pairMaps (a.cell K)).pipeMaps (maskCellPiece (s.rows K) p.val q.val)

private def leafValue : Leaf s.cells s.parts s.nulls s.credits → Values P (Mat s.width s.width)
  | .inl (.inl none) => global a
  | .inl (.inl (some ⟨K,p,q⟩)) =>
      ((cellEmbed a K).pairMaps (piece a K p q)).pipeMaps (realPullback (s.rows K) s.width 1)
  | .inl (.inr (j,b)) => ((null a).pipeMaps (formAt j)).pipeMaps (signedNull s.width b)
  | .inr j => ((creditEmbed a j).pairMaps (a.credit j)).pipeMaps (realPullback _ s.width 2)

private def forms : Values P (Forms s.leaves s.width) :=
  stackForms (fun i => leafValue a (s.leafAt i))

private def assemble : TensorMap [P] [Forms s.nodes s.width, NodeColumns s.nodes s.width s.columns] :=
  let p := topology a
  (collect (.cons p.leafOwner (.cons (forms a) (.cons p.parent (.cons p.front
    (.cons p.columnOwner (.cons (columnsView a) .nil))))))).pipeMaps
    (SignedTree.assemble s.nodes s.leaves s.columns s.width)

private def assembledInput (ν : Fin s.nodes) : Values P (Mat s.width s.width) :=
  ((assemble a).pipeMaps (.ret (.cons .here .nil))).pipeMaps (formAt ν)

private def nodeColumns (ν : Fin s.nodes) : Values P (Mat s.width s.columns) :=
  ((assemble a).pipeMaps (.ret (.cons (.next .here) .nil))).pipeMaps (formAt ν)

private def nodeFront (ν : Fin s.nodes) : Values P (Mat s.width s.width) :=
  (topology a).front.pipeMaps (formAt ν)

private def nodePivot (ν : Fin s.nodes) : Values P (Flags s.width) :=
  (topology a).pivot.pipeMaps (flagRowAt ν)

private def nodeSlack (ν : Fin s.nodes) : Values P (Vec s.width) :=
  (topology a).slack.pipeMaps (realRowAt ν)

private def nodeOffset (ν : Fin s.nodes) :=
  Packed.nodeOffset s.sharedFields s.width (Packed.NodeCodes.shape ∘ s.node) ν

private def realProgram (ν : Fin s.nodes) (pos : ℕ) : RealPrograms P s.width pos s.columns :=
  let atField := Packed.fieldOffset (nodeOffset (s := s) ν) ((Packed.NodeShape.real pos).fields s.width)
  { input := a.tree.pipeMaps (Packed.realMatrix (atField 0))
    base := a.tree.pipeMaps (Packed.realMatrix (atField 1))
    E := a.tree.pipeMaps (Packed.realMatrix (atField 2))
    F := a.tree.pipeMaps (Packed.realMatrix (atField 3))
    pivotValue := a.tree.pipeMaps (Packed.realVector (atField 4))
    weight := a.tree.pipeMaps (Packed.realVector (atField 5))
    radius := a.tree.pipeMaps (Packed.realVector (atField 6))
    plusCols := a.tree.pipeMaps (Packed.realMatrix (atField 7))
    assembled := assembledInput a ν
    front := nodeFront a ν
    pivots := nodePivot a ν
    treeSlack := nodeSlack a ν
    minusCols := nodeColumns a ν }

private def complexProgram (ν : Fin s.nodes) (codes : Packed.ComplexCodes n neg) :
    ComplexNode.ComplexPrograms P n pos neg s.width s.columns :=
  let atField := Packed.fieldOffset (nodeOffset (s := s) ν)
    ((Packed.NodeShape.complex n pos neg).fields s.width)
  { input := a.tree.pipeMaps (Packed.complexMatrix (atField 0))
    base := a.tree.pipeMaps (Packed.complexMatrix (atField 1))
    E := a.tree.pipeMaps (Packed.realMatrix (atField 2))
    F := a.tree.pipeMaps (Packed.realMatrix (atField 3))
    pivotValue := a.tree.pipeMaps (Packed.realVector (atField 4))
    weight := a.tree.pipeMaps (Packed.realVector (atField 5))
    radius := a.tree.pipeMaps (Packed.realVector (atField 6))
    plusCols := a.tree.pipeMaps (Packed.complexMatrix (atField 7))
    minusCols := a.tree.pipeMaps (Packed.complexMatrix (atField 8))
    pivots := a.tree.pipeMaps (Packed.intVector codes.pivots)
    realIndex := a.tree.pipeMaps (Packed.intVector codes.realIndex)
    imagIndex := a.tree.pipeMaps (Packed.intVector codes.imagIndex)
    imagSign := a.tree.pipeMaps (Packed.realVector (atField 9))
    factor := a.tree.pipeMaps (Packed.realScalar (atField 10))
    assembled := assembledInput a ν
    front := nodeFront a ν
    treePivot := nodePivot a ν
    treeSlack := nodeSlack a ν
    columnOwner := (topology a).columnOwner
    columns := columnsView a
    placeRe := a.tree.pipeMaps (Packed.intVector codes.placeRe)
    placeIm := a.tree.pipeMaps (Packed.intVector codes.placeIm) }

private def nodeRegion (ν : Fin s.nodes) : Region P (Tests s.width) :=
  match s.node ν with
  | .real pos => (realProgram a ν pos).region
  | .complex _ pos _ codes => ((complexProgram a ν (pos := pos) codes).region ν.val)

/-- Compile the topology, owner and node checks from static dimensions and addresses. -/
def Sources.certificate : Certificate P (Tests s.width) :=
  Program.certificate ((topology a).regions s.root ++ (List.finRange s.nodes).map (nodeRegion a))

end Compiler

namespace Plan
variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} (p : Plan l)

private def swap : Leaf n p.parts p.nulls l.patchCount → Leaf n p.parts p.nulls l.patchCount
  | .inl (.inl (some ⟨K,a,b⟩)) => .inl (.inl (some ⟨K,b,a⟩))
  | index => index

def compiler : Compiler where
  cells := n
  slaved := p.slaved
  free := p.free
  nodes := p.nodes
  root := p.root
  columns := p.columns
  nulls := p.nulls
  parts := p.parts
  credits := l.patchCount
  leaves := p.leaves
  leafAt := p.leaf.symm
  partner i := (p.leaf (p.swap (p.leaf.symm i))).val
  rows := l.rowCount
  embeddingRows := l.embeddingCount
  cellAddress K i := (l.embeddingRow ⟨K, (l.cellRow K).symm i⟩).val
  creditRows j := (l.patch j).dataCount
  creditAddress j i := (l.embeddingRow ⟨l.creditOwner j i, .inl (.inl (l.creditCoord j i))⟩).val
  part K i := (p.partOf K i).val
  parent := p.parent
  leafOwner := p.leafOwner
  columnOwner := p.columnOwner
  pivots := p.pivots
  node := p.node

abbrev Data := p.compiler.Data

def sources (cellView : Values P Q) (tree : Values P p.Data) : Compiler.Sources p.compiler P :=
  ⟨tree, fun K => cellView.pipeMaps (l.cellForm K), fun j => cellView.pipeMaps (l.patch j).credit⟩

/-- This certificate is fixed by the discrete plan and the parent tensor views. -/
def certificate (cellView : Values P Q) (tree : Values P p.Data) : Certificate P (Tests p.width) :=
  (p.sources cellView tree).certificate

end Plan
end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
