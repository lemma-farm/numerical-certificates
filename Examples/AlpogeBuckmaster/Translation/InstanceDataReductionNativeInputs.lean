import Claims
import Translation.AssemblyCellCoverSources
import Translation.CellReductionNativeCharges
import Translation.InstanceDataReductionNativePacked
import Translation.TreeCandidateKeySources
import Translation.TreeCandidateStaticCompiler
import Translation.TreeRowNative

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell
open AssemblyCellBlocks.Packed (CellPlan CoverViews)
open CellCalculusRecord (project)
noncomputable section

/-- All seven dependent paper records share these finite layouts and parent
views. The signed tree, row reasons and matrix shapes are fixed before the
parent tensor is quantified. -/
structure InputLayout (s : Reduction.Layout n width c e m) (a : Sources s P) where
  reps : Finset (ℤ × ℤ)
  shells : ℕ
  offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)]
  globalError : TensorMap [P] [R0]
  tree : TreeCandidate.Static.Plan (a.cells.forReduction s a.reduction)
  keys : TreeCandidate.Static.KeyTable P (rowLayout s).rowShift tree.keys
  treeInput : TensorMap [P] [tree.Data]
  rowPlan : TreeRowNative.Plan tree
  rowSources : TreeRowNative.Sources rowPlan P
  cellPlan : CellPlan n
  assembly : cellPlan.Inputs P (a.cells.forReduction s a.reduction).rowCount (parameters s)
  cover : CoverViews P n e m a.exteriorWidth

def InputLayout.inputs (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) : AlpogeBuckmaster.Inputs :=
  let u := a.data w
  let B := entries s a v.shells v.offset w
  let D := replayData s a w v.reps B
  let l := a.cells.forReduction s a.reduction
  let same := cellMesh s a w v.reps B
  let Q := l.withCharges w D same
  let R := l.decodeWithPins w D same
  let keys := v.keys.values l w v.tree D same
  let plan := v.tree.realize w D same keys
  let codes := v.tree.codes w D same keys
  let raw := TreeCandidate.Packed.tables plan codes (project v.treeInput w)
  let T := TreeCandidate.decode plan raw
  let reasons := v.rowPlan.decode w D same v.rowSources w keys raw
  let rows := TreeRowConditions.decodeRows plan raw reasons
  let chart := (WeightEnclosure.decodeWeights s.weights.weights (Reduction.weightData s u)).chart
  let Y := v.cover.rawEntries l w D same v.assembly s.weights.weights chart a.exterior a.exteriorData
    rows
  { k := parameters s, C := Fin c, nE := e, nM := m,
    D := Q, X := instanceData s u, R := R, T := T, Y := Y,
    N := ReductionNumbers.decode s.base (Reduction.root s u) v.globalError w, B := B }

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a) (w : Tensor P)

theorem InputLayout.instance_eq : (v.inputs s a w).X = instanceData s (a.data w) := rfl

theorem InputLayout.numbers_eq : (v.inputs s a w).N =
    ReductionNumbers.decode s.base (Reduction.root s (a.data w)) v.globalError w := rfl

theorem InputLayout.entries_eq : (v.inputs s a w).B = entries s a v.shells v.offset w := rfl

/-- The cell charge projection used by the dependent record construction
agrees exactly with the one used by the native reduction checks. -/
theorem InputLayout.layer_eq (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P) :
    (v.inputs s a w).D = decodePacked s a v.shells v.offset w v.reps :=
  withCharges_eq s a w v.reps _

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
