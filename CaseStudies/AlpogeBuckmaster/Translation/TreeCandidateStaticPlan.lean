import Translation.TreeCandidateRecord

namespace AlpogeBuckmaster.Translation.TreeCandidate.Static
open NumericalCertificates SignedTree Breakdown.CertCell
open Breakdown.CellCert.CellCoordinates
open Breakdown.CellCert.CellFormula (CellLayout)
open CellCalculusRecord (FiniteLayout NativeVar)
noncomputable section

abbrev Leaf (cells : ℕ) (parts : Fin cells → ℕ) (nulls credits : ℕ) :=
  ((Option (Σ K : Fin cells, Fin (parts K) × Fin (parts K))) ⊕ (Fin nulls × Bool)) ⊕ Fin credits

/-- Fixed row keys and signed-tree codes in the native cell ordering. -/
structure Plan {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n} (l : FiniteLayout Q shift k) where
  slaved : ℕ
  free : ℕ
  nodes : ℕ
  root : Fin nodes
  columns : ℕ
  parts : Fin n → ℕ
  nulls : ℕ
  leaves : ℕ
  leaf : Leaf n parts nulls l.patchCount ≃ Fin leaves
  partOf : ∀ K, Fin (l.rowCount K) → Fin (parts K)
  evalCell : Fin slaved → Option (Σ K : Fin n, NativeVar shift K)
  evalKappa : Fin slaved → Option (Fin k)
  evalImag : Fin slaved → Bool
  keys : ℕ
  slavedKey : Fin slaved → Option ((ℤ × ℤ) × Fin keys)
  gaugeClasses : ℕ
  endpoints : ℕ
  parent : Fin nodes → ℤ
  leafOwner : Fin leaves → ℤ
  columnOwner : Fin columns → ℤ
  pivots : Fin nodes → Fin (slaved + free) → ℤ
  gauge : TreeGauge.Codes gaugeClasses keys
  ends : Fin endpoints → GaugeEndpoint gaugeClasses keys
  node : Fin nodes → Packed.NodeCodes

namespace Plan

variable {n k : ℕ} {Q : TensorTy} {shift : RowShift.Layout n}
variable {l : FiniteLayout Q shift k} (p : Plan l)

abbrev width := p.slaved + p.free

/-- Physical key values are decoded later. The signed-tree compiler uses only
their finite addresses. -/
structure KeyValues where
  dictionary : Fin p.keys → SkeletonKey
  keyLayout : CellLayout

private abbrev cellAt (l : FiniteLayout Q shift k) (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) : Fin n :=
  K.cast (congrArg CellMesh.count same).symm

private def leafFor (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) :
    LeafIndex (l.decodeWithPins w D same) (p.parts ∘ cellAt l w D same) p.nulls ≃ Fin p.leaves := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    exact p.leaf

private def evalCellFor (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (i : Fin p.slaved) :
    Option (Σ K : Fin D.mesh.count, CellCalculus.CellVar D.mesh K ((l.decodeWithPins w D same).layouts K)) := by
  cases D with
  | mk cert pieces bounds given givenHess givenLabels azimuthOrder mesh rows model modelErrors charges
      pinValues actuatorValues coercivity formCoercivity pinWeight =>
    dsimp at same
    subst mesh
    exact (p.evalCell i).map fun a => ⟨a.1, cast (l.toLayout.cellVar_eq w a.1).symm a.2⟩

/-- Interpret the same finite addresses in the row types of the decoded cell entry. -/
def realize (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    Layout (l.decodeWithPins w D same) where
  slaved := p.slaved
  free := p.free
  nodes := p.nodes
  root := p.root
  parts := p.parts ∘ cellAt l w D same
  nulls := p.nulls
  columns := p.columns
  leaves := p.leaves
  leaf := p.leafFor w D same
  rows := l.rowCount ∘ cellAt l w D same
  cellRow := l.paperRow w D same
  embeddingRows := l.embeddingCount
  embeddingRow := l.paperEmbedding w D same
  partOf K := p.partOf (cellAt l w D same K)
  evalCell := p.evalCellFor w D same
  evalKappa := p.evalKappa
  evalImag := p.evalImag
  keys := p.keys
  dictionary := keys.dictionary
  slavedKey := p.slavedKey
  keyLayout := keys.keyLayout
  gaugeClasses := p.gaugeClasses
  endpoints := p.endpoints

def codes (w : Tensor Q) (D : CellLayerData k C nE nM)
    (same : l.toLayout.mesh w = D.mesh) (keys : p.KeyValues) :
    Packed.Codes (p.realize w D same keys) where
  parent := p.parent
  leafOwner := p.leafOwner
  columnOwner := p.columnOwner
  pivots := p.pivots
  gauge := p.gauge
  ends := p.ends
  node := p.node

end Plan
end
end AlpogeBuckmaster.Translation.TreeCandidate.Static
