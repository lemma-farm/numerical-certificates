import Translation.AssemblyEliminationNativeWitness
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.AssemblyGammaNativeRangeInstalled
import Translation.EnergyLeafNative
import Translation.AssemblyRowFunctionalNativeCoreLayout
import Translation.InstanceDataReductionNativeRows

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly
open CellCalculusRecord (FiniteLayout)
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination
open AssemblyGamma (nativeRange_matrix_eval)
open private eliminationEnergy from Translation.AssemblyEliminationNativeSchedule
open TreeGaugePhysical (Queries)
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges InputLayout.inputs
  InputLayout.rowAxes InputLayout.potentialAxes InputLayout.rowBlockTables InputLayout.rowSeeds
  TreeCandidate.Program.read CellCalculusRecord.project
  CellCalculusRecord.FiniteLayout.decodeWithPins CellCalculusRecord.FiniteLayout.decode
  CellCalculusRecord.withPinProfiles CellCalculusRecord.Fields.toPaper CellPlan.axes CellPlan.cell
  CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh
  AssemblyGamma.nativeRangeFromPlan CoverViews.rawEntries InputLayout.eliminationProgram

attribute [local irreducible] AssemblyElimination.rowRangeMatrixWithHead
  AssemblyGamma.nativeRangeOn TreeCandidate.decode TreeRowConditions.decodeRows
  CellPlan.nativeEliminationCertificate CellPlan.formViews EnergyLeaf.nativeEnergyFormMap

set_option maxRecDepth 2500
set_option quotPrecheck false
set_option hygiene false

set_option maxHeartbeats 180000 in
private theorem nativeRange_point {shift : RowShift.Layout n} {l : FiniteLayout P shift k}
    (p : TreeCandidate.Static.Plan l) (tree : Values P p.Data) (value : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh value = D.mesh) (keys : p.KeyValues)
    (rowPlan : TreeRowNative.Plan p) (sources : TreeRowNative.Sources rowPlan P)
    (query : Queries P l.embeddingCount t p.keys) (cellPlan : CellPlan n)
    (range : (AssemblyGamma.nativeRangeFromPlan p tree value D same keys rowPlan sources query).Matches value)
    (K : Fin D.mesh.count) :
    let Q := l.withCharges value D same
    let R := l.decodeWithPins value D same
    let L := cellPlan.axes l value D same
    let decoded := p.realize value D same keys
    let table := TreeCandidate.Packed.tables decoded (p.codes value D same keys) (read tree value)
    let rows := TreeRowConditions.decodeRows decoded table (rowPlan.decode value D same sources value keys table)
    let column := AssemblyGamma.nativeRangeColumns p tree value D same keys K
    let f := AssemblyGamma.nativeRangeOn rowPlan tree query (TreeRowNative.nativeCell l value D same K)
    ∀ i u, read f value (pairCoord i u) =
      rowRangeMatrixWithHead (D := Q) (R := R) rows K (finiteHeadUnit (D := Q) (R := R) K)
        ((L.var K).symm i) (column.symm u) := by
  intro Q R L decoded table rows column f i u
  have h := nativeRange_matrix_eval p tree value D same keys rowPlan sources query cellPlan range K
  exact congrFun h (pairCoord i u)

variable {n width c e m : ℕ} {P : TensorTy}

variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)

local notation "L₀" => a.cells.forReduction s a.reduction
local notation "shift" => (rowLayout s).rowShift

variable (q : Queries P (L₀).embeddingCount terms v.tree.keys)
variable (radial height : (I : Fin n) → TensorMap [P] [EnergyLeaf.BasisCoefficients (FiniteLayout.basisDegree shift I)])

variable (value : Tensor P)

local notation "I" => v.inputs s a value
local notation "D₀" => v.layerSource s a value
local notation "same" => v.sameMesh s a value
local notation "Q₀" => (L₀).withCharges value D₀ same
local notation "R₀" => (L₀).decodeWithPins value D₀ same
local notation "common" => v.nativeRange s a value q
local notation "columns" => AssemblyGamma.nativeRangeColumns v.tree v.treeInput value D₀ same
  (v.keyValues s a value)
local notation "axes" => v.cellPlan.axes L₀ value D₀ same
local notation "E" => (L₀).energyTables radial height value D₀ same
local notation "keys" => v.keyValues s a value
local notation "plan" => v.tree.realize value D₀ same keys
local notation "raw" => TreeCandidate.Packed.tables plan (v.tree.codes value D₀ same keys)
  (TreeCandidate.Program.read v.treeInput value)
local notation "decodedRows" => TreeRowConditions.decodeRows plan raw
  (v.rowPlan.decode value D₀ same v.rowSources value keys raw)

set_option maxHeartbeats 400000 in
private def eliminationSeeds
    (closed : ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box) :
    Seeds Q₀ R₀ (TreeCandidate.decode plan raw) := by
  simpa only [InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes,
    InputLayout.layerSource, InputLayout.sameMesh, InputLayout.keyValues, cellLayout] using
    (v.rowPackedSeeds s a value closed).decode value

set_option maxHeartbeats 200000 in
private theorem eliminationSeeds_rows
    (closed : ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box) :
    (eliminationSeeds s a v value closed).rows = decodedRows := by
  simp only [eliminationSeeds, InputLayout.rowPackedSeeds, CoverViews.seeds, PackedSeeds.decode,
    InputLayout.treeLayout, InputLayout.treeTables, InputLayout.treeCodes, InputLayout.layerSource,
    InputLayout.keyValues, InputLayout.rowsLayout, cellLayout, id_eq]

set_option maxHeartbeats 240000 in
private theorem eliminationChecks_onLayer
    (D : CellLayerData (parameters s) (Fin c) e m)
    (sameD : (L₀).toLayout.mesh value = D.mesh)
    (keyData : v.tree.KeyValues)
    (passing : IncludedAt value (v.eliminationProgram s a q radial height).premise
      (v.eliminationProgram s a q radial height).conclusion)
    (cell : CellCalculusConditions ((L₀).withCharges value D sameD)
      ((L₀).decodeWithPins value D sameD))
    (mesh : IsCellMesh D.mesh)
    (order : D.azimuthOrder = (shift).rows.azimuthOrder)
    (range : (AssemblyGamma.nativeRangeFromPlan v.tree v.treeInput value D sameD keyData
      v.rowPlan v.rowSources q).Matches value)
    (energy : ∀ K : Fin D.mesh.count,
      ((L₀).energyTables radial height value D sameD K).Matches ((L₀).decodeWithPins value D sameD)) :
    let X := v.tree.realize value D sameD keyData
    let Y := TreeCandidate.Packed.tables X (v.tree.codes value D sameD keyData) (read v.treeInput value)
    let T := TreeCandidate.decode X Y
    let Q := (L₀).withCharges value D sameD
    let R := (L₀).decodeWithPins value D sameD
    let L := v.cellPlan.axes L₀ value D sameD
    let W := v.assembly.blockTables L₀ value D sameD
    let col := AssemblyGamma.nativeRangeColumns v.tree v.treeInput value D sameD keyData
    let leaves := TreeCandidate.leafLayout X Y
    let leafData := TreeCandidate.leafTables X Y
    let tables := (L₀).energyTables radial height value D sameD
    ∀ (seed : Seeds Q R T),
      seed.rows = TreeRowConditions.decodeRows X Y
        (v.rowPlan.decode value D sameD v.rowSources value keyData Y) →
      EliminationChecks L W seed col leaves leafData tables := by
  intro X Y T Q R L W col leaves leafData tables seed rows
  have linkRange (K : Fin D.mesh.count)
      (i : Fin ((L₀).rowCount (K.cast (congrArg CellMesh.count sameD).symm)))
      (u : Fin (v.eliminationCols s a (K.cast (congrArg CellMesh.count sameD).symm))) :
      read (v.rangeMap s a q (K.cast (congrArg CellMesh.count sameD).symm)) value (pairCoord i u) =
        rowRangeMatrixWithHead (D := Q) (R := R) seed.rows K
          (finiteHeadUnit (D := Q) (R := R) K) ((L.var K).symm i) ((col K).symm u) := by
    rw [rows]
    exact nativeRange_point v.tree v.treeInput value D sameD keyData v.rowPlan v.rowSources q
      v.cellPlan range K i u
  have linkEnergy (K : Fin D.mesh.count) i j :=
    EnergyLeaf.nativeEnergyFormMap_eval L₀ radial height value D sameD K order (mesh.box_valid K)
      (cell.layouts_valid K) (energy K).basis i j
  exact v.cellPlan.eliminationChecks_of_nativeWitness L₀ D v.assembly (shift).rows.azimuthOrder
    (v.eliminationCols s a) (v.rangeMap s a q) (eliminationEnergy s a radial height) value passing sameD order
    seed col leaves leafData (TreeCandidate.leafTables_matches X Y) tables linkRange linkEnergy

set_option maxHeartbeats 220000 in
/-- Replay the elimination tests on the entries, coordinates, and energy
tables of the installed input tuple. -/
theorem InputLayout.eliminationChecks_of_witness
    (passing : IncludedAt value (v.eliminationProgram s a q radial height).premise
      (v.eliminationProgram s a q radial height).conclusion)
    (cell : CellCalculusConditions Q₀ R₀)
    (mesh : IsCellMesh (D₀).mesh)
    (order : (D₀).azimuthOrder = (shift).rows.azimuthOrder)
    (range : (common).Matches value)
    (hEnergy : ∀ K : Fin (D₀).mesh.count, (E K).Matches (R₀))
    (closed : ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box) :
    EliminationChecks (D := Q₀) (R := R₀) (T := TreeCandidate.decode plan raw)
      (rangeWidth := fun K => v.eliminationCols s a (K.cast (congrArg CellMesh.count same).symm))
      (treeRows := (plan).rows) (total := (plan).embeddingRows)
      (treeWidth := (plan).width) (nulls := (plan).nulls)
      (v.cellPlan.axes L₀ value D₀ same) (v.assembly.blockTables L₀ value D₀ same)
      (eliminationSeeds s a v value closed)
      columns (TreeCandidate.leafLayout plan raw) (TreeCandidate.leafTables plan raw) E := by
  exact eliminationChecks_onLayer s a v q radial height value D₀ same keys passing cell mesh order range hEnergy
    (eliminationSeeds s a v value closed) (eliminationSeeds_rows s a v value closed)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
