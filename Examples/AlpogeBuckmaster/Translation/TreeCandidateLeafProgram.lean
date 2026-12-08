import Translation.TreeCandidateSlices
import Translation.TreeCandidateIntVector
import Translation.TreeCandidatePack

namespace AlpogeBuckmaster.Translation.TreeCandidate.Program
open NumericalCertificates RealNode SignedTree Breakdown.CertCell
open ComplexNode (CMat CVec)
open TensorMap (pipeMaps_eval pairMaps_eval)
open private cellAddress creditAddress cellParts cellEmbedding creditEmbedding cellPiece nullMatrix
  LeafTables.value from Translation.TreeLeaves
open private vec_eta pair_eta from Translation.TreeCandidate
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- One parent tensor supplies the tree block and the two families of native leaf matrices. -/
structure LeafSources (s : Layout R) (c : Packed.Codes s) (P : TensorTy) where
  tree : Values P (Packed.Data s c)
  cell : ∀ K, Values P (CMat (s.rows K) (s.rows K))
  credit : ∀ j : Fin R.creditCount,
    Values P (CMat (R.creditPatch j).dataCount (R.creditPatch j).dataCount)

variable {s : Layout R} {c : Packed.Codes s}

private theorem readInt (f : Fin n → ℤ) (w : Tensor (CVec m)) :
    read (Packed.intVector f) w = fun o => f (o 0) := Packed.intVector_read f w

def LeafSources.decoded (a : LeafSources s c P) (w : Tensor P) : Tables s :=
  Packed.tables s c (read a.tree w)

structure LeafSources.Agreement (a : LeafSources s c P) (w : Tensor P) : Prop where
  cell : ∀ K, read (a.cell K) w = (leafTables s (a.decoded w)).cell K
  credit : ∀ j, read (a.credit j) w = (leafTables s (a.decoded w)).credit j

def LeafSources.parent (a : LeafSources s c P) := a.tree.pipeMaps (Packed.parentMap s c)
def LeafSources.leafOwner (a : LeafSources s c P) := a.tree.pipeMaps (Packed.leafOwnerMap s c)
def LeafSources.columnOwner (a : LeafSources s c P) := a.tree.pipeMaps (Packed.columnOwnerMap s c)
def LeafSources.pivot (a : LeafSources s c P) := a.tree.pipeMaps (Packed.pivotMap s c)
def LeafSources.slack (a : LeafSources s c P) := a.tree.pipeMaps (Packed.slackMap s c)
def LeafSources.front (a : LeafSources s c P) := a.tree.pipeMaps (Packed.frontMap s c)
def LeafSources.columns (a : LeafSources s c P) := a.tree.pipeMaps (Packed.columnsMap s c)
def LeafSources.embedding (a : LeafSources s c P) := a.tree.pipeMaps (Packed.embeddingMap s c)
def LeafSources.global (a : LeafSources s c P) := a.tree.pipeMaps (Packed.globalMap s c)
def LeafSources.null (a : LeafSources s c P) := a.tree.pipeMaps (Packed.nullMap s c)

@[simp] theorem LeafSources.parent_read (a : LeafSources s c P) (w : Tensor P) :
    read a.parent w = (a.decoded w).parent := read_pipeMaps _ _ _

@[simp] theorem LeafSources.leafOwner_read (a : LeafSources s c P) (w : Tensor P) :
    read a.leafOwner w = (a.decoded w).leafOwner := read_pipeMaps _ _ _

@[simp] theorem LeafSources.columnOwner_read (a : LeafSources s c P) (w : Tensor P) :
    read a.columnOwner w = (a.decoded w).columnOwner := read_pipeMaps _ _ _

@[simp] theorem LeafSources.pivot_read (a : LeafSources s c P) (w : Tensor P) :
    read a.pivot w = (a.decoded w).pivots := read_pipeMaps _ _ _

@[simp] theorem LeafSources.slack_read (a : LeafSources s c P) (w : Tensor P) :
    read a.slack w = (a.decoded w).slack := read_pipeMaps _ _ _

@[simp] theorem LeafSources.front_read (a : LeafSources s c P) (w : Tensor P) :
    read a.front w = (a.decoded w).front := read_pipeMaps _ _ _

@[simp] theorem LeafSources.columns_read (a : LeafSources s c P) (w : Tensor P) :
    read a.columns w = (a.decoded w).columns := read_pipeMaps _ _ _

@[simp] theorem LeafSources.embedding_read (a : LeafSources s c P) (w : Tensor P) :
    read a.embedding w = (a.decoded w).embedding := read_pipeMaps _ _ _

@[simp] theorem LeafSources.global_read (a : LeafSources s c P) (w : Tensor P) :
    read a.global w = (a.decoded w).global := read_pipeMaps _ _ _

@[simp] theorem LeafSources.null_read (a : LeafSources s c P) (w : Tensor P) :
    read a.null w = (a.decoded w).null := read_pipeMaps _ _ _

private def cellEmbed (a : LeafSources s c P) (K : Fin D.mesh.count) :
    Values P (CMat (s.rows K) s.width) :=
  let addr := a.tree.pipeMaps
    (Packed.intVector (fun i : Fin (s.rows K) => (s.embeddingRow ⟨K,(s.cellRow K).symm i⟩).val))
  (addr.pairMaps a.embedding).pipeMaps (gatherRows (s.rows K) s.embeddingRows s.width)

private def creditEmbed (a : LeafSources s c P) (j : Fin R.creditCount) :
    Values P (CMat (R.creditPatch j).dataCount s.width) :=
  let addr := a.tree.pipeMaps (Packed.intVector
    (fun i => (s.embeddingRow ⟨R.creditOwner j i,.inl (.inl (R.creditCoord j i))⟩).val))
  (addr.pairMaps a.embedding).pipeMaps (gatherRows _ s.embeddingRows s.width)

private def piece (a : LeafSources s c P) (K : Fin D.mesh.count) (p q : Fin (s.parts K)) :
    Values P (CMat (s.rows K) (s.rows K)) :=
  let part := a.tree.pipeMaps (Packed.intVector
    (fun i : Fin (s.rows K) => (s.partOf K (s.cellRow K ((s.cellRow K).symm i))).val))
  (part.pairMaps (a.cell K)).pipeMaps (maskCellPiece (s.rows K) p.val q.val)

private def leafValue (a : LeafSources s c P) : LeafIndex R s.parts s.nulls → Values P (Mat s.width s.width)
  | .inl (.inl none) => a.global
  | .inl (.inl (some ⟨K,p,q⟩)) =>
      ((cellEmbed a K).pairMaps (piece a K p q)).pipeMaps (realPullback (s.rows K) s.width 1)
  | .inl (.inr (j,b)) => (a.null.pipeMaps (formAt j)).pipeMaps (signedNull s.width b)
  | .inr j => ((creditEmbed a j).pairMaps (a.credit j)).pipeMaps (realPullback _ s.width 2)

def LeafSources.forms (a : LeafSources s c P) : Values P (Forms s.leaves s.width) :=
  stackForms (fun i => leafValue a (s.leaf.symm i))

private theorem leafValue_read (a : LeafSources s c P) (w : Tensor P) (h : a.Agreement w)
    (l : LeafIndex R s.parts s.nulls) :
    read (leafValue a l) w = LeafTables.value (leafTables s (a.decoded w)) (leafLayout s (a.decoded w)) l := by
  match l with
  | .inl (.inl none) => exact a.global_read w
  | .inl (.inl (some ⟨K,p,q⟩)) =>
    simp only [leafValue, read_pairKernel, cellEmbed, piece, a.embedding_read w, read_pipeMaps, readInt, h.cell K,
      LeafTables.value, cellEmbedding, cellPiece]
    rfl
  | .inl (.inr (j,b)) =>
    simp only [leafValue, read_pipeMaps, a.null_read w, LeafTables.value]
    congr 1
    funext o
    rw [← pair_eta o]
    exact formAt_read _ _ _ _
  | .inr j =>
    simp only [leafValue, read_pairKernel, creditEmbed, a.embedding_read w, read_pipeMaps, readInt, h.credit j,
      LeafTables.value, creditEmbedding]
    rfl

theorem LeafSources.forms_read (a : LeafSources s c P) (w : Tensor P) (h : a.Agreement w) :
    read a.forms w = (leafTables s (a.decoded w)).forms (leafLayout s (a.decoded w)) s.leaf := by
  funext o
  have eq : formCoord (o 0) (o 1) (o 2) = o := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))) i
  rw [← eq]
  exact (stackForms_read _ w _ _ _).trans (congrFun (leafValue_read a w h _) _)

def LeafSources.assemble (a : LeafSources s c P) :
    TensorMap [P] [Forms s.nodes s.width,NodeColumns s.nodes s.width s.columns] :=
  (collect (.cons a.leafOwner (.cons a.forms (.cons a.parent (.cons a.front
    (.cons a.columnOwner (.cons a.columns .nil))))))).pipeMaps
    (SignedTree.assemble s.nodes s.leaves s.columns s.width)

theorem LeafSources.assemble_read (a : LeafSources s c P) (w : Tensor P) (h : a.Agreement w)
    (ok : ValidTopology s.root (assemblyTables s (a.decoded w))) :
    a.assemble.eval (.cons w .nil) =
      (SignedTree.assemble s.nodes s.leaves s.columns s.width).eval
        (treeEntryAssemblyTables (decode s (a.decoded w)) (Equiv.refl _) s.leaf (Equiv.refl _)
          (leafLayout s (a.decoded w)).coord
          ((leafTables s (a.decoded w)).forms (leafLayout s (a.decoded w)) s.leaf)
          (a.decoded w).front).assembleArgs := by
  rw [assembly_eq s (a.decoded w) ok]
  simp only [LeafSources.assemble,pipeMaps_eval,collect_cons_eval,a.leafOwner_read,a.forms_read w h,
    a.parent_read,a.front_read,a.columnOwner_read,a.columns_read]
  rfl

def LeafSources.assembledInput (a : LeafSources s c P) (ν : Fin s.nodes) : Values P (Mat s.width s.width) :=
  (a.assemble.pipeMaps (.ret (.cons .here .nil))).pipeMaps (formAt ν)

def LeafSources.nodeColumns (a : LeafSources s c P) (ν : Fin s.nodes) : Values P (Mat s.width s.columns) :=
  (a.assemble.pipeMaps (.ret (.cons (.next .here) .nil))).pipeMaps (formAt ν)

def LeafSources.nodeFront (a : LeafSources s c P) (ν : Fin s.nodes) : Values P (Mat s.width s.width) :=
  a.front.pipeMaps (formAt ν)

def LeafSources.nodePivot (a : LeafSources s c P) (ν : Fin s.nodes) : Values P (Flags s.width) :=
  a.pivot.pipeMaps (flagRowAt ν)

def LeafSources.nodeSlack (a : LeafSources s c P) (ν : Fin s.nodes) : Values P (Vec s.width) :=
  a.slack.pipeMaps (realRowAt ν)

theorem LeafSources.assembledInput_read (a : LeafSources s c P) (w : Tensor P) (h : a.Agreement w)
    (ok : ValidTopology s.root (assemblyTables s (a.decoded w))) (ν : Fin s.nodes) :
    let d := a.decoded w
    let e := leafLayout s d
    let t := treeEntryAssemblyTables (decode s d) (Equiv.refl _) s.leaf (Equiv.refl _) e.coord
      ((leafTables s d).forms e s.leaf) d.front
    read (a.assembledInput ν) w = fun o => ((SignedTree.assemble s.nodes s.leaves s.columns s.width).eval
      t.assembleArgs).get .here (formCoord ν (o 0) (o 1)) := by
  intro d e t
  rw [LeafSources.assembledInput,read_pipeMaps]
  have data : read (a.assemble.pipeMaps (.ret (.cons .here .nil))) w =
      ((SignedTree.assemble s.nodes s.leaves s.columns s.width).eval t.assembleArgs).get .here := by
    unfold read
    rw [pipeMaps_eval,a.assemble_read w h ok]
    rfl
  rw [data]
  funext o
  rw [← pair_eta o]
  exact formAt_read _ _ _ _

theorem LeafSources.nodeColumns_read (a : LeafSources s c P) (w : Tensor P) (h : a.Agreement w)
    (ok : ValidTopology s.root (assemblyTables s (a.decoded w))) (ν : Fin s.nodes) :
    let d := a.decoded w
    let e := leafLayout s d
    let t := treeEntryAssemblyTables (decode s d) (Equiv.refl _) s.leaf (Equiv.refl _) e.coord
      ((leafTables s d).forms e s.leaf) d.front
    read (a.nodeColumns ν) w = fun o => ((SignedTree.assemble s.nodes s.leaves s.columns s.width).eval
      t.assembleArgs).get (.next .here) (formCoord ν (o 0) (o 1)) := by
  intro d e t
  rw [LeafSources.nodeColumns,read_pipeMaps]
  have data : read (a.assemble.pipeMaps (.ret (.cons (.next .here) .nil))) w =
      ((SignedTree.assemble s.nodes s.leaves s.columns s.width).eval t.assembleArgs).get (.next .here) := by
    unfold read
    rw [pipeMaps_eval,a.assemble_read w h ok]
    rfl
  rw [data]
  funext o
  rw [← pair_eta o]
  exact formAt_read _ _ _ _

theorem LeafSources.nodeFront_read (a : LeafSources s c P) (w : Tensor P) (ν : Fin s.nodes) :
    read (a.nodeFront ν) w = fun o => (a.decoded w).front (formCoord ν (o 0) (o 1)) := by
  rw [LeafSources.nodeFront,read_pipeMaps,a.front_read]
  funext o
  rw [← pair_eta o]
  exact formAt_read _ _ _ _

theorem LeafSources.nodePivot_read (a : LeafSources s c P) (w : Tensor P) (ν : Fin s.nodes) :
    read (a.nodePivot ν) w = fun o => (a.decoded w).pivots (pairCoord ν (o 0)) := by
  rw [LeafSources.nodePivot,read_pipeMaps,a.pivot_read]
  funext o
  rw [← vec_eta o]
  exact flagRowAt_read _ _ _

theorem LeafSources.nodeSlack_read (a : LeafSources s c P) (w : Tensor P) (ν : Fin s.nodes) :
    read (a.nodeSlack ν) w = fun o => (a.decoded w).slack (pairCoord ν (o 0)) := by
  rw [LeafSources.nodeSlack,read_pipeMaps,a.slack_read]
  funext o
  rw [← vec_eta o]
  exact realRowAt_read _ _ _

end
end AlpogeBuckmaster.Translation.TreeCandidate.Program
