import Translation.AssemblyCellLayerConditions
import Translation.AssemblyRowFunctionalNativeCoreLayout
import Translation.CellReductionNativeActuators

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
local notation "AX" => v.rowAxes s a w
local notation "W" => v.rowBlockTables s a w

theorem InputLayout.entryActuatorsClosed :
    ∀ i, ((I).D.actuatorValues i).IsConjugateClosed (I).D.mesh.box :=
  actuators_closed s a w v.reps (entries s a v.shells v.offset w)

variable (radial height : (K : Fin n) → TensorMap [P]
    [EnergyLeaf.BasisCoefficients (basisDegree (rowLayout s).rowShift K)])
local notation "cellEnergy" => v.rowEnergy s a w radial height
local notation "seed₀" => v.rowSeeds s a w (v.entryActuatorsClosed s a w)
variable {rangeWidth rank crossDegree : Fin (I).D.mesh.count → ℕ}
variable (columns : ∀ K, RangeColumn (I).T K ≃ Fin (rangeWidth K))
variable {treeRows : Fin (I).D.mesh.count → ℕ} {total treeWidth nulls : ℕ}
variable {tree : SignedTree.LeafLayout (I).T treeRows total treeWidth nulls}
variable {raw : SignedTree.LeafTables (I).R treeRows total treeWidth nulls}

/-- All twenty entry clauses use the assembly, row reasons, range columns and
local matrices of the native tuple. -/
theorem InputLayout.entryConditions_of_replays
    (inst : Instance.IsRowInstance (I).D (I).X.rowWeightMax)
    (companion : CompanionConditions (I).Y (I).N.globalError)
    {weight : AssemblyRows.WeightFactors (I).Y.assembly rank}
    (entries : AssemblyCellBlocks.EntryChecks (AX) (W) (seed₀) weight)
    (functions : AssemblyRows.RowFunctionalInputs (I).Y.assembly (I).Y.coupling)
    (bounds : AssemblyRows.CrossDegreeBounds (I).Y.assembly crossDegree)
    (band : AssemblyRows.BandCrossChecks bounds (bandFields (AX) (W)))
    (tail : BulkTailMatches (AX) (W) (seed₀).actuatorModel)
    (rowMap : AssemblyRows.FiniteRowMapChecks bounds (fun K => (cellEnergy K).basis) (I).Y.rows
      rangeWidth columns)
    (hTree : raw.Matches tree)
    (elimination : EliminationChecks (AX) (W) (seed₀) columns tree raw cellEnergy)
    (basis : ∀ K, (cellEnergy K).Matches (I).R) :
    CellLayerEntryConditions (I).D (I).R (I).T (I).N.globalError (I).Y :=
  AssemblyCellBlocks.entryConditions_of_bulkChecks (L := AX) (w := W) (s := seed₀)
    (tree := tree) (raw := raw) (energy := cellEnergy) inst companion entries functions
    bounds band tail rowMap hTree basis elimination

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
