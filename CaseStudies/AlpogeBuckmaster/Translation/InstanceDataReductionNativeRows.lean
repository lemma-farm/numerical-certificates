import Translation.InstanceDataReductionNativeInputs
import Translation.TreeRowConditions
import Translation.NativeRowConditionsGiven

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell
open CellCalculusRecord (project)
noncomputable section

set_option maxHeartbeats 1200000
set_option hygiene false
set_option maxRecDepth 2200

variable (s : Reduction.Layout n width c e m) (a : Sources s P)
  (v : InputLayout s a) (w : Tensor P)

abbrev InputLayout.layerSource :=
  replayData s a w v.reps (entries s a v.shells v.offset w)

abbrev cellLayout (s : Reduction.Layout n width c e m) (a : Sources s P) := a.cells.forReduction s a.reduction

abbrev InputLayout.sameMesh :=
  cellMesh s a w v.reps (entries s a v.shells v.offset w)

abbrev InputLayout.keyValues :=
  v.keys.values (cellLayout s a) w v.tree (v.layerSource s a w) (v.sameMesh s a w)

abbrev InputLayout.treeLayout :=
  v.tree.realize w (v.layerSource s a w) (v.sameMesh s a w) (v.keyValues s a w)

abbrev InputLayout.treeCodes :=
  v.tree.codes w (v.layerSource s a w) (v.sameMesh s a w) (v.keyValues s a w)

abbrev InputLayout.treeTables :=
  TreeCandidate.Packed.tables (v.treeLayout s a w) (v.treeCodes s a w) (project v.treeInput w)

abbrev InputLayout.rowsLayout :=
  v.rowPlan.decode w (v.layerSource s a w) (v.sameMesh s a w) v.rowSources w
    (v.keyValues s a w) (v.treeTables s a w)


end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
