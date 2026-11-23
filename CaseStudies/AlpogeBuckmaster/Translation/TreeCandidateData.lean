import Auxiliary.TreeCandidateBasePoint
import Translation.TreeCandidateGauge
import Translation.TreeLeaves

namespace AlpogeBuckmaster.Translation.TreeCandidate
open NumericalCertificates RealNode ComplexNode SignedTree Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates
noncomputable section

variable {D : CellLayerData k C nE nM}

abbrev LeafIndex (R : CellCalculus.CellCalculusEntry D) (parts : Fin D.mesh.count → ℕ) (nulls : ℕ) :=
  ((Option (Σ K : Fin D.mesh.count, Fin (parts K) × Fin (parts K))) ⊕ (Fin nulls × Bool)) ⊕ Fin R.creditCount

/-- The finite indices and the addresses of cell, multiplier and key rows.
Cell row types come from the supplied cell-calculus entry. -/
structure Layout (R : CellCalculus.CellCalculusEntry D) where
  slaved : ℕ
  free : ℕ
  nodes : ℕ
  root : Fin nodes
  parts : Fin D.mesh.count → ℕ
  nulls : ℕ
  columns : ℕ
  leaves : ℕ
  leaf : LeafIndex R parts nulls ≃ Fin leaves
  rows : Fin D.mesh.count → ℕ
  cellRow : ∀ K, CellRow R K ≃ Fin (rows K)
  embeddingRows : ℕ
  embeddingRow : (Σ K, CellRow R K) ≃ Fin embeddingRows
  partOf : ∀ K, Fin (rows K) → Fin (parts K)
  evalCell : Fin slaved → Option (Σ K : Fin D.mesh.count, CellCalculus.CellVar D.mesh K (R.layouts K))
  evalKappa : Fin slaved → Option (Fin k)
  evalImag : Fin slaved → Bool
  keys : ℕ
  dictionary : Fin keys → SkeletonKey
  slavedKey : Fin slaved → Option ((ℤ × ℤ) × Fin keys)
  keyLayout : Breakdown.CellCert.CellFormula.CellLayout
  gaugeClasses : ℕ
  endpoints : ℕ

variable {R : CellCalculus.CellCalculusEntry D}

abbrev Layout.width (s : Layout R) := s.slaved + s.free

/-- Independent tree tables. The cell and credit forms are already fields of
`R`, so there are no separate copies of their matrix entries here. -/
structure Tables (s : Layout R) where
  embedding : Tensor (CMat s.embeddingRows s.width)
  global : Tensor (Mat s.width s.width)
  null : Tensor (Forms s.nulls s.width)
  freeMap : Tensor (Mat s.slaved s.free)
  parent : Tensor (Flags s.nodes)
  leafOwner : Tensor (Flags s.leaves)
  columnOwner : Tensor (Flags s.columns)
  pivots : Tensor (PivotFlags s.nodes s.width)
  slack : Tensor (Mat s.nodes s.width)
  columns : Tensor (Mat s.width s.columns)
  front : Tensor (Forms s.nodes s.width)
  gauge : TreeGauge.Codes s.gaugeClasses s.keys
  ends : Fin s.endpoints → GaugeEndpoint s.gaugeClasses s.keys

def owner (s : Layout R) (d : Tables s) (l : LeafIndex R s.parts s.nulls) : Fin s.nodes :=
  (decodeNode s.nodes (d.leafOwner (vecCoord (s.leaf l)))).getD s.root

def columnOwner (s : Layout R) (d : Tables s) (j : Fin s.columns) : Fin s.nodes :=
  (decodeNode s.nodes (d.columnOwner (vecCoord j))).getD s.root

/-- Decode the concrete paper tree. The global, piece, null and credit
owners all read the same finite leaf owner table. -/
def decode (s : Layout R) (d : Tables s) : TreeEntry D R where
  Slaved := Fin s.slaved
  slavedFintype := inferInstance
  Free := Fin s.free
  freeFintype := inferInstance
  embed K a i := d.embedding (pairCoord (s.embeddingRow ⟨K,a⟩) (finSumFinEquiv i))
  globalLeaf i j := d.global (pairCoord (finSumFinEquiv i) (finSumFinEquiv j))
  evalCell := s.evalCell
  evalKappa := s.evalKappa
  evalImag := s.evalImag
  freeMap i j := d.freeMap (pairCoord i j)
  Node := Fin s.nodes
  nodeFintype := inferInstance
  parent i := decodeNode s.nodes (d.parent (vecCoord i))
  root := s.root
  Part K := Fin (s.parts K)
  partFintype _ := inferInstance
  partOf K x := s.partOf K (s.cellRow K x)
  pieceNode K p q := owner s d (.inl (.inl (some ⟨K,p,q⟩)))
  NullPair := Fin s.nulls
  nullPairFintype := inferInstance
  nullPairForm p i j := d.null (formCoord p (finSumFinEquiv i) (finSumFinEquiv j))
  nullPairNode p sign := owner s d (.inl (.inr (p,sign)))
  globalNode := owner s d (.inl (.inl none))
  creditNode j := owner s d (.inr j)
  pivots ν := Finset.univ.filter (fun i => d.pivots (pairCoord ν (finSumFinEquiv i)) ≠ 0)
  slack ν i := d.slack (pairCoord ν (finSumFinEquiv i))
  Column := Fin s.columns
  columnFintype := inferInstance
  columnNode := columnOwner s d
  column j i := d.columns (pairCoord (finSumFinEquiv i) j)
  basePoint := TreeCandidate.basePoint D
  skelKey i := (s.slavedKey i).map fun a => (a.1,s.dictionary a.2)
  keyLayout := s.keyLayout
  gauge := decodeGauge d.gauge s.dictionary d.ends

def leafLayout (s : Layout R) (d : Tables s) : LeafLayout (decode s d) s.rows s.embeddingRows s.width s.nulls where
  coord := finSumFinEquiv
  cellRow := s.cellRow
  embeddingRow := s.embeddingRow
  partId _ := ⟨fun p => p.val, fun p q h => by
    change (p.val : ℤ) = (q.val : ℤ) at h
    exact Fin.ext (by exact_mod_cast h)⟩
  null := Equiv.refl _

/-- Read the cell form from `R.cellForm K`. Read each credit matrix from
`R.creditPatch j`; the leaf evaluator obtains its rows via `R.creditOwner`
and `R.creditCoord`. The same embedding is used for both leaf kinds. -/
def leafTables (s : Layout R) (d : Tables s) : LeafTables R s.rows s.embeddingRows s.width s.nulls where
  embedding := d.embedding
  cell K u := R.cellForm K ((s.cellRow K).symm (u 0)) ((s.cellRow K).symm (u 1))
  global := d.global
  null := d.null
  credit j u := (R.creditPatch j).credit (u 0) (u 1)

theorem leafTables_matches (s : Layout R) (d : Tables s) : (leafTables s d).Matches (leafLayout s d) := by
  refine ⟨fun _ _ _ => rfl, ?_, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  intro K a b
  change R.cellForm K ((s.cellRow K).symm (s.cellRow K a)) ((s.cellRow K).symm (s.cellRow K b)) = _
  rw [(s.cellRow K).symm_apply_apply,(s.cellRow K).symm_apply_apply]

theorem gauge_matches (s : Layout R) (d : Tables s) :
    TreeGauge.CodesMatch (decode s d).gauge d.gauge s.dictionary :=
  decodeGauge_codesMatch d.gauge s.dictionary d.ends

/-- The front is the same matrix used in assembly and every node test. -/
def front (s : Layout R) (d : Tables s) : (decode s d).Node →
    Matrix ((decode s d).Slaved ⊕ (decode s d).Free) ((decode s d).Slaved ⊕ (decode s d).Free) ℝ :=
  decodeFront (Equiv.refl _) finSumFinEquiv d.front

end
end AlpogeBuckmaster.Translation.TreeCandidate
