import Translation.AssemblyCellLayerConditions
import Translation.AssemblyRowFunctionalNativeCoreLayout
import Translation.CellReductionNativeActuators
import Translation.AssemblyGammaNativeRangeInstalled
import Translation.InstanceDataReductionNativeRows

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates Breakdown.CertCell Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyElimination
open CellCalculusRecord.FiniteLayout (basisDegree)
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option maxHeartbeats 1800000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P)
    (v : InputLayout s a) (w : Tensor P)
local notation "I" => v.inputs s a w
local notation "geom₀" => a.cells.forReduction s a.reduction
local notation "D₀" => v.layerSource s a w
local notation "same₀" => v.sameMesh s a w
local notation "Q₀" => (geom₀).withCharges w D₀ same₀
local notation "R₀" => (geom₀).decodeWithPins w D₀ same₀
local notation "AX" => v.cellPlan.axes geom₀ w D₀ same₀
local notation "W" => v.assembly.blockTables geom₀ w D₀ same₀
local notation "keys₀" => v.keyValues s a w
local notation "plan₀" => v.tree.realize w D₀ same₀ keys₀
local notation "table₀" => TreeCandidate.Packed.tables plan₀ (v.tree.codes w D₀ same₀ keys₀)
  (TreeCandidate.Program.read v.treeInput w)
local notation "tree₀" => TreeCandidate.decode plan₀ table₀
local notation "row₀" => TreeRowConditions.decodeRows plan₀ table₀
  (v.rowPlan.decode w D₀ same₀ v.rowSources w keys₀ table₀)

theorem InputLayout.entryActuatorsClosed :
    ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box :=
  actuators_closed s a w v.reps (entries s a v.shells v.offset w)

variable (radial height : (K : Fin n) → TensorMap [P]
    [EnergyLeaf.BasisCoefficients (basisDegree (rowLayout s).rowShift K)])
local notation "cellEnergy" => v.rowEnergy s a w radial height
local notation "seed₀" => (v.rowPackedSeeds s a w (v.entryActuatorsClosed s a w)).decode w
local notation "layerEntries₀" => decodeEntries AX W seed₀
local notation "asm₀" => (layerEntries₀).assembly
variable {rank crossDegree : Fin (D₀).mesh.count → ℕ}
local notation "cols" => AssemblyGamma.nativeRangeColumns v.tree v.treeInput w
  (v.layerSource s a w) (v.sameMesh s a w) (v.keyValues s a w)
local notation "width₀" => v.rangeWidth s a w

set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CoverViews.rawEntries TreeCandidate.Program.read
  CellCalculusRecord.project CellCalculusRecord.FiniteLayout.withCharges
  InputLayout.rowSeeds InputLayout.rowPackedSeeds AssemblyCellBlocks.decodeEntries
  AssemblyCellBlocks.decodeAssembly AssemblyCellBlocks.Seeds.actuatorModel
attribute [local irreducible] AssemblyRows.FiniteRowMapChecks TreeRowConditions.decodeRows TreeCandidate.decode
variable {treeRows : Fin (D₀).mesh.count → ℕ} {total treeWidth nulls : ℕ}
variable {tree : SignedTree.LeafLayout tree₀ treeRows total treeWidth nulls}
variable {raw : SignedTree.LeafTables R₀ treeRows total treeWidth nulls}

/-- All twenty entry clauses use the assembly, row reasons, range columns and
local matrices of the native tuple. -/
theorem InputLayout.entryConditions_of_replays
    (inst : Instance.IsRowInstance (I).D (I).X.rowWeightMax)
    (companion : CompanionConditions (I).Y (I).N.globalError)
    {weight : AssemblyRows.WeightFactors asm₀ rank}
    (entries : AssemblyCellBlocks.EntryChecks (AX) (W) (seed₀) weight)
    (functions : AssemblyRows.RowFunctionalInputs (I).Y.assembly (I).Y.coupling)
    (bounds : AssemblyRows.CrossDegreeBounds asm₀ crossDegree)
    (band : AssemblyRows.BandCrossChecks bounds (bandFields (AX) (W)))
    (tail : BulkTailMatches (AX) (W) (seed₀).actuatorModel)
    (rowMap : AssemblyRows.FiniteRowMapChecks (D := Q₀) (R := R₀) (T := tree₀) (A := asm₀)
      bounds (fun K => (cellEnergy K).basis) row₀ width₀ cols)
    (hTree : raw.Matches tree)
    (elimination : EliminationChecks (AX) (W) (seed₀) cols tree raw cellEnergy)
    (basis : ∀ K, (cellEnergy K).Matches R₀) :
    CellLayerEntryConditions (I).D (I).R (I).T (I).N.globalError (I).Y := by
  have assemble := AssemblyCellBlocks.entryConditions_of_bulkChecks (D := Q₀) (R := R₀) (T := tree₀)
    (L := AX) (w := W) (s := seed₀) (tree := tree) (raw := raw) (energy := cellEnergy)
    (columns := cols) (e := (I).N.globalError) (τ := (I).X.rowWeightMax)
    (rank := rank) (F := weight) (crossDegree := crossDegree)
  have nativeInst : Instance.IsRowInstance Q₀ (I).X.rowWeightMax := by
    simpa only [InputLayout.inputs] using inst
  have nativeCompanions : CompanionConditions layerEntries₀ (I).N.globalError := by
    simpa only [InputLayout.inputs, CoverViews.rawEntries, decodeEntries, InputLayout.rowPackedSeeds,
      CoverViews.seeds, PackedSeeds.decode] using! companion
  have prepared := assemble nativeInst nativeCompanions entries
  have nativeFunctions : AssemblyRows.RowFunctionalInputs (asm₀) (layerEntries₀).coupling := by
    simpa only [InputLayout.inputs, CoverViews.rawEntries, decodeEntries, InputLayout.rowPackedSeeds,
      CoverViews.seeds, PackedSeeds.decode] using! functions
  have completed := prepared nativeFunctions bounds band tail rowMap hTree basis elimination
  simpa only [InputLayout.inputs, CoverViews.rawEntries, decodeEntries, InputLayout.rowPackedSeeds,
    CoverViews.seeds, PackedSeeds.decode] using! completed

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
