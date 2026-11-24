import Translation.CellReductionEntryCompiler
import Translation.AssemblyRowFunctionalNativeMatrixReplay
import Translation.AssemblyRowFunctionalNativeTestLayout
import Translation.AssemblyRowFunctionalNativeBandStatic
import Translation.AssemblyRowFunctionalNativeTailReplay
import Translation.AssemblyRowFunctionalNativeActuatorReductionPair
import Translation.AssemblyRowFunctionalNativeGroupReduction
import Translation.AssemblyRowFunctionalNativeFunctions
import Translation.AssemblyRowFunctionalNativeBudgetReplay
import Translation.CellReductionNativeActuators

namespace AlpogeBuckmaster.Translation.CellReduction.EntryLayout

open NumericalCertificates RealNode Breakdown.CellLayerSystem Breakdown.CertCell Assembly CellCalculus AssemblyCellBlocks
open AssemblyCellBlocks.Packed AssemblyRows AssemblyRows.NativeProgram
open TreeCandidate.Program (read)
open InstanceData.Reduction (Layout rowLayout)
open InstanceData.Reduction.Native
open CellCalculusRecord (NativePivotBases)
open CellCalculusRecord.FiniteLayout (basisDegree)
open EnergyLeaf (BasisCoefficients)
open private bandTables from Translation.AssemblyRowFunctionalNativeBandLayout
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1600000

variable {n width c e m envelopeDegree : ℕ} {P : TensorTy}
variable {s : Layout n width c e m} {a : Sources s P} {v : InputLayout s a}
    (l : EntryLayout s a v envelopeDegree)
local notation "shift" => (rowLayout s).rowShift
local notation "cells" => a.cells.forReduction s a.reduction

variable (radial height : ∀ K : Fin n, TensorMap [P] [BasisCoefficients (basisDegree shift K)])
    (faces : NativePivotBases P shift)

local notation "checks" => l.rowChecks radial height faces

variable (w : (checks).certificate.witness)
local notation "I" => v.inputs s a w.val
local notation "B" => InstanceData.Reduction.Native.entries s a v.shells v.offset w.val
local notation "closed" => actuators_closed s a w.val v.reps B
local notation "S" => v.nativeRange s a w.val l.query
local notation "D₀" => v.layerSource s a w.val
local notation "same₀" => v.sameMesh s a w.val

private def shapePass : (v.rowShapeCertificate s a).witness :=
  ⟨w.val, (checks).pass w ⟨_, v.rowShapeCertificate s a⟩ (by simp [rowChecks])⟩

private def bandPass : (TreeCandidate.Program.certificate (v.nativeBandRegions s a)).witness :=
  ⟨w.val, (checks).pass w ⟨_, TreeCandidate.Program.certificate (v.nativeBandRegions s a)⟩ (by simp [rowChecks])⟩

private def tailPass : (TreeCandidate.Program.certificate
    (v.rowTailRegions s a l.projection l.covered (v.nativeRowTailCross s a))).witness :=
  ⟨w.val, (checks).pass w ⟨_, TreeCandidate.Program.certificate
    (v.rowTailRegions s a l.projection l.covered (v.nativeRowTailCross s a))⟩ (by simp [rowChecks])⟩

private abbrev mapPass : (v.rowMapCertificate s a radial height faces (staticCrossDegree s) l.query).witness :=
  ⟨w.val, (checks).pass w ⟨_, v.rowMapCertificate s a radial height faces (staticCrossDegree s) l.query⟩ (by simp [rowChecks])⟩

private def actuatorPass : ((PackedActuatorLayout.onReduction s a v.assembly l.envelope).certificate
    (shift).rows.azimuthOrder).witness :=
  ⟨w.val, (checks).pass w ⟨_, (PackedActuatorLayout.onReduction s a v.assembly l.envelope).certificate (shift).rows.azimuthOrder⟩ (by simp [rowChecks])⟩

private def rowBudgetPass : (staticRowBudgetCertificate cells v.assembly s.model (rowModelInput s a)
    rowPiMap (staticCrossDegree s)).witness :=
  ⟨w.val, (checks).pass w ⟨_, staticRowBudgetCertificate cells v.assembly s.model (rowModelInput s a) rowPiMap (staticCrossDegree s)⟩ (by simp [rowChecks])⟩

set_option allowUnsafeReducibility true in
attribute [local reducible] CellCalculusRecord.FiniteLayout.withCharges

theorem replayBand :
    BandCrossChecks (v.staticCrossBounds s a w.val)
      (bandFields (v.rowAxes s a w.val) (v.rowBlockTables s a w.val)) := by
  simpa only [bandPass, bandTables, InputLayout.inputs, CoverViews.rawEntries,
    InputLayout.rowAxes, InputLayout.potentialAxes, InputLayout.rowBlockTables, id_eq] using
    v.nativeBandChecks s a (bandPass l radial height faces w)

theorem replayTail (row : (RowShift.certificate shift).witness)
    (rowEq : row.val = (cells).toLayout.rowData w.val) (mesh : IsCellMesh (I).D.mesh) :
    BulkTailMatches (v.rowAxes s a w.val) (v.rowBlockTables s a w.val)
      (v.rowSeeds s a w.val (closed)).actuatorModel := by
  simpa only [tailPass, InputLayout.inputs, InputLayout.rowAxes, InputLayout.potentialAxes,
    InputLayout.rowBlockTables, Seeds.actuatorModel, id_eq] using
    v.bulkTailChecks_of_native s a l.projection l.covered (tailPass l radial height faces w)
      row rowEq mesh

section RowMap

set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CoverViews.rawEntries
  TreeCandidate.Program.read CellCalculusRecord.project
  CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh CellPlan.axes CellPlan.cell
  AssemblyCellBlocks.decodeAssembly AssemblyCellBlocks.decodeBlocks AssemblyGamma.nativeRangeFromPlan
  AssemblyCellBlocks.decodeEntries AssemblyCellBlocks.Seeds.actuatorModel
  CellPlan.Inputs.blockTables CellPlan.tables
attribute [local irreducible] AssemblyGamma.nativePaperRow finiteRowFunctionalMatrix
  AssemblyElimination.rowRangeMatrixWithHead AssemblyGamma.nativeRangeOn
  TreeCandidate.decode TreeRowConditions.decodeRows FiniteRowMapChecks

local notation "layer₀" => (cells).withCharges w.val D₀ same₀
local notation "rec₀" => (cells).decodeWithPins w.val D₀ same₀
local notation "axes₀" => v.cellPlan.axes cells w.val D₀ same₀
local notation "asm₀" => AssemblyCellBlocks.decodeAssembly axes₀ (v.assembly.blockTables cells w.val D₀ same₀)
  (cellActuatorModel layer₀)
local notation "keys₀" => v.keyValues s a w.val
local notation "plan₀" => v.tree.realize w.val D₀ same₀ keys₀
local notation "table₀" => TreeCandidate.Packed.tables plan₀ (v.tree.codes w.val D₀ same₀ keys₀)
  (read v.treeInput w.val)
local notation "row₀" => TreeRowConditions.decodeRows plan₀ table₀
  (v.rowPlan.decode w.val D₀ same₀ v.rowSources w.val keys₀ table₀)
local notation "width₀" => v.rangeWidth s a w.val
local notation "column₀" => AssemblyGamma.nativeRangeColumns v.tree v.treeInput w.val D₀ same₀ keys₀
local notation "bounds₀" => v.staticCrossBounds_onNativeLayer s a w.val asm₀

attribute [local irreducible] InputLayout.RowMapQuadratureMatches

set_option backward.isDefEq.respectTransparency false in
theorem replayRowMap
    (range : (S).Matches w.val)
    (quadrature : v.RowMapQuadratureMatches s a radial height faces (staticCrossDegree s) w.val bounds₀) :
    FiniteRowMapChecks (D := layer₀) (R := rec₀) (A := asm₀) bounds₀
      (fun K => (v.rowEnergy s a w.val radial height K).basis) row₀ width₀ column₀ :=
  v.rowMapChecks_of_compiled s a radial height faces (staticCrossDegree s) l.query
    (mapPass l radial height faces w) (closed) bounds₀ range quadrature

end RowMap

variable (pair : PairSurrogate.Native.PackedLayout cells)
local notation "pairCert" => PairSurrogate.Native.PackedLayout.certificate
  (PairSurrogate.Native.onReduction s a pair) ProfileKey.azimuthOrder

private theorem chargedActuatorClosed {g : RowShift.Layout n}
    (layout : CellCalculusRecord.FiniteLayout P g k) (x : Tensor P)
    (data : CellLayerData k C e m) (sameMesh : layout.toLayout.mesh x = data.mesh)
    (closedData : ∀ i, (data.actuatorValues i).IsConjugateClosed data.mesh.box) :
    let charged := layout.withCharges x data sameMesh
    ∀ i, (charged.actuatorValues i).IsConjugateClosed charged.mesh.box :=
  closedData

theorem replayFunctions
    (passed : IncludedAt w.val (pairCert).premise (pairCert).conclusion)
    (modes : (PairSurrogate.Native.onReduction s a pair).ModalFacts w.val
      (InstanceData.Reduction.Native.shape s (a.data w.val)))
    (inst : Instance.IsRowInstance (I).D (I).X.rowWeightMax)
    (rows : RowConditions (I).D (I).R (I).Y.assembly)
    (cell : CellCalculusConditions (I).D (I).R) :
    RowFunctionalInputs (I).Y.assembly (I).Y.coupling :=
  let same := cellMesh s a w.val v.reps B
  let data := replayData s a w.val v.reps B
  let D := (cells).withCharges w.val data same
  let R := (cells).decodeWithPins w.val data same
  let A := decodeAssembly (D := D) (R := R) (v.cellPlan.axes cells w.val data same)
    (v.assembly.blockTables cells w.val data same) (cellActuatorModel D)
  let aw := actuatorPass l radial height faces w
  let budget := v.rowBudgetChecks_of_native s a (rowBudgetPass l radial height faces w) inst.values.mesh_valid
  let shape : TestShapeChecks A := by
    simpa only [shapePass, A, D, R, data, same, InputLayout.inputs, CoverViews.rawEntries] using
      v.rowShapeChecks_of_native s a (shapePass l radial height faces w) rows cell
  let conditions : RowConditions D R A := by
    simpa only [A, InputLayout.inputs, CoverViews.rawEntries] using rows
  let actuators := actuatorRows_of_reductionPair s a pair v.assembly l.envelope v.reps B aw
    same inst.values.mesh_valid passed modes
  let groups := group_on_reduction s a v.assembly l.envelope v.reps B aw same
  let functional := NativeRowFunctionChecks.mk (D := D) (R := R) (A := A)
    (degree := envelopeDegree) (P := P)
    (w := w.val) (sampler := reductionPairSampler s a pair w.val v.reps B same passed modes)
    (envelopes := l.envelope.decode cells w.val data same A)
    budget shape actuators groups
  let cellConditions : CellCalculusConditions D R := by
    simpa only [D, R, InputLayout.inputs] using cell
  let F := InstanceData.Reduction.Native.shape s (a.data w.val)
  let rawMode := (PairSurrogate.Native.onReduction s a pair).actuatorModes w.val data F modes
    (PairSurrogate.Native.replay_actuator_eq s a w.val v.reps B F)
  let modeProof := rawMode.ofPhysicalEq (Q := D) (fun _ => rfl)
  let closedModel := chargedActuatorClosed cells w.val data same (closed)
  by
    simpa only [InputLayout.inputs, CoverViews.rawEntries, A, D, R, data, same, rowBudgetPass] using
      functional.inputs inst conditions cellConditions modeProof closedModel (fun _ => rfl)

end
end AlpogeBuckmaster.Translation.CellReduction.EntryLayout
