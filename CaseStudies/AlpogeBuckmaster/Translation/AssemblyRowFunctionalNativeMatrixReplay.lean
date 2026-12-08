import Translation.AssemblyRowFunctionalNativeMatrixSchedule
import Translation.AssemblyRowFunctionalNativeCoreLayout
import Translation.AssemblyGammaNativeRangeInstalled
import Translation.AssemblyGammaNativeRangeRowAlignment
import Translation.AssemblyGammaNativeResiduals
import Translation.InstanceDataReductionNativeRows

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus AssemblyCellBlocks.Packed AssemblyRows
open CellCalculusRecord.FiniteLayout (basisDegree)
open TreeGaugePhysical (Queries)
open private matrixEta from Translation.AssemblyGammaNativeResiduals
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1600000
set_option maxRecDepth 2400

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "layout₀" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells
local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)
variable (radial height : ∀ K, Values P (EnergyLeaf.BasisCoefficients (basisDegree shift K)))
variable (faceBases : CellCalculusRecord.NativePivotBases P shift) (degree : Fin n → ℕ)
variable (q : Queries P (layout₀).embeddingCount terms v.tree.keys)

set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CoverViews.rawEntries
  CellCalculusRecord.FiniteLayout.withCharges TreeCandidate.Program.read CellCalculusRecord.project
  CellCalculusRecord.Layout.mesh CellCalculusLayout.mesh CellMesh.decodeMesh CellPlan.axes CellPlan.cell
  AssemblyCellBlocks.decodeAssembly AssemblyCellBlocks.decodeBlocks AssemblyGamma.nativeRangeFromPlan
  AssemblyCellBlocks.decodeEntries AssemblyCellBlocks.Seeds.actuatorModel
  CellPlan.Inputs.blockTables CellPlan.tables
attribute [local irreducible] AssemblyGamma.nativePaperRow finiteRowFunctionalMatrix
  AssemblyElimination.rowRangeMatrixWithHead AssemblyGamma.nativeRangeOn
  TreeCandidate.decode TreeRowConditions.decodeRows FiniteRowMapChecks

section Quadrature

variable (x : Tensor P)
local notation "source₀" => v.layerSource s a x
local notation "mesh₀" => v.sameMesh s a x
local notation "layer₀" => (layout₀).withCharges x source₀ mesh₀
local notation "calculus₀" => (layout₀).decodeWithPins x source₀ mesh₀
local notation "assembly₀" => AssemblyCellBlocks.decodeAssembly
  (v.cellPlan.axes layout₀ x source₀ mesh₀) (v.assembly.blockTables layout₀ x source₀ mesh₀)
  (cellActuatorModel layer₀)

/-- The compiled quadrature evaluates the finite row functional at every native row coordinate. -/
def InputLayout.RowMapQuadratureMatches (bounds : CrossDegreeBounds assembly₀ degree) : Prop :=
  ∀ (K : Fin (source₀).mesh.count) (y : CellVars layer₀ calculus₀ K)
    (i : Fin ((assembly₀).blocks K).rowCount),
    read (v.rowQuadrature s a radial height faceBases degree (v.rangeCell s a x K)) x
      (pairCoord i (AssemblyGamma.nativePaperRow (l := layout₀) x source₀ mesh₀ K y)) =
    finiteRowFunctionalMatrix (D := layer₀) (R := calculus₀) (A := assembly₀) bounds
      (fun K => (v.rowEnergy s a x radial height K).basis) K i y

end Quadrature

variable (w : (v.rowMapCertificate s a radial height faceBases degree q).witness)
local notation "I" => InputLayout.inputs s a v w.val
local notation "D₀" => v.layerSource s a w.val
local notation "same₀" => v.sameMesh s a w.val
local notation "d₀" => (layout₀).withCharges w.val D₀ same₀
local notation "rec₀" => (layout₀).decodeWithPins w.val D₀ same₀
local notation "Axes₀" => v.cellPlan.axes layout₀ w.val D₀ same₀
local notation "Asm" => AssemblyCellBlocks.decodeAssembly Axes₀ (v.assembly.blockTables layout₀ w.val D₀ same₀)
  (cellActuatorModel d₀)
local notation "S" => InputLayout.nativeRange s a v w.val q
local notation "keys₀" => v.keyValues s a w.val
local notation "plan₀" => v.tree.realize w.val D₀ same₀ keys₀
local notation "table₀" => TreeCandidate.Packed.tables plan₀ (v.tree.codes w.val D₀ same₀ keys₀)
  (read v.treeInput w.val)
local notation "tree₀" => TreeCandidate.decode plan₀ table₀
local notation "row₀" => TreeRowConditions.decodeRows plan₀ table₀
  (v.rowPlan.decode w.val D₀ same₀ v.rowSources w.val keys₀ table₀)
local notation "width₀" => v.rangeWidth s a w.val
local notation "columns₀" => AssemblyGamma.nativeRangeColumns v.tree v.treeInput w.val D₀ same₀
  (v.keyValues s a w.val)
local notation "RhsBasis" => fun K => (v.rowEnergy s a w.val radial height K).basis

set_option backward.isDefEq.respectTransparency false in
theorem InputLayout.rowMapChecks_of_compiled
    (closed : ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box)
    (bounds : CrossDegreeBounds Asm degree)
    (range : (S).Matches w.val)
    (quadrature : v.RowMapQuadratureMatches s a radial height faceBases degree w.val bounds) :
    FiniteRowMapChecks (D := d₀) (R := rec₀) (A := Asm) bounds RhsBasis
      row₀ width₀ columns₀ := by
  unfold InputLayout.RowMapQuadratureMatches at quadrature
  let L := Axes₀
  let D := D₀
  let same := same₀
  let chart := (WeightEnclosure.decodeWeights s.weights.weights (Reduction.weightData s (a.data w.val))).chart
  let companions := v.cover.rawEntries layout₀ w.val D same v.assembly s.weights.weights chart
    a.exterior a.exteriorData (T := tree₀) row₀
  let seeds : AssemblyCellBlocks.Seeds d₀ rec₀ tree₀ :=
    { actuatorClosed := closed
      coupling := companions.coupling
      offModes := companions.offModes
      exterior := companions.exterior
      farField := companions.farField
      rows := row₀ }
  let raw := (v.cellPlan.width_axes layout₀ w.val D same).symm ▸ v.assembly.blocks
  let codes (K : Fin (D₀).mesh.count) : Codes (L.cell K) := v.assembly.codes (v.rangeCell s a w.val K)
  let column := columns₀
  let basis := RhsBasis
  let matrix K := v.rowQuadrature s a radial height faceBases degree (v.rangeCell s a w.val K)
  let rangeMap K := v.rangeMap s a q (v.rangeCell s a w.val K)
  let packed := packedRowMapCheck_finite (D := d₀) (R := rec₀) (T := tree₀)
    L codes seeds raw w.val (count := fun K => (v.rowEnergy s a w.val radial height K).basisCount)
    basis (rangeWidth := width₀) column (degree := degree)
  let run := packed bounds matrix rangeMap
  have aligned := AssemblyGamma.nativeAxesRow_cancel layout₀ v.cellPlan w.val D₀ same₀
  refine run ?_ ?_ ?_
  · intro K
    funext o
    let x := (L.var K).symm (o 1)
    have point := quadrature K x (o 0)
    have index := (congrArg (pairCoord (o 0)) (aligned K (o 1))).trans (matrixEta o)
    have readIndex := congrArg (read (matrix K) w.val) index
    exact readIndex.symm.trans point
  · intro K
    funext o
    have atCoord := congrFun (AssemblyGamma.nativeRange_matrix_eval v.tree v.treeInput w.val D₀ same₀
      (v.keyValues s a w.val) v.rowPlan v.rowSources q v.cellPlan range K) o
    refine Eq.trans ?_ (atCoord.trans ?_)
    · rfl
    · have rows_eq : row₀ = seeds.rows := rfl
      have row_eq : ((Axes₀).var K).symm (o 0) = (L.var K).symm (o 0) := rfl
      have col_eq : (columns₀ K).symm (o 1) = (column K).symm (o 1) := rfl
      conv_rhs => rw [← rows_eq, ← row_eq, ← col_eq]
  · intro K ε he
    let K' := v.rangeCell s a w.val K
    have raw_eq := v.assembly.rawRowMap_eq layout₀ w.val D₀ same₀ K
    have mem :
        v.assembly.rowMapRegion K' (matrix K) (rangeMap K) ∈
          v.rowMapRegions s a radial height faceBases degree q :=
      List.mem_ofFn.mpr ⟨K', rfl⟩
    exact (congrArg (fun rawMap : Values P (CMat (L.cell K).rows (L.cell K).vars) =>
      (RowMapProgram.check rawMap (matrix K) (rangeMap K)).Mem w.val
        (tests (fun _ : Fin 0 => 0) ε)) raw_eq).mp
      (witness_mem _ w _ mem _ _ he)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
