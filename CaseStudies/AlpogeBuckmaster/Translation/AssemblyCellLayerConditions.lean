import Translation.AssemblyCellLayerElimination
import Translation.AssemblyRowMapQuadrature
import Translation.AssemblyRowBand
import Translation.AssemblyCellLayerProjectionReplay

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks
open Breakdown.CertCell CellCalculus Assembly MeasureTheory
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- Clauses proved by the companion charge, coupling, exterior, and tree layers.
Their statement keeps them tied to the same decoded entry used for the row checks. -/
structure CompanionConditions (Y : CellLayerEntries D R T) (e : ℝ) : Prop where
  charges : EntryChargesRegular D R
  leaves : ∀ K ι i j, AEStronglyMeasurable (fun p => (R.leaves K).localMatrix ι p i j)
      (volume.restrict (D.mesh.box K).rect) ∧
    ∃ c : ℝ, ∀ p ∈ (D.mesh.box K).rect, ‖(R.leaves K).localMatrix ι p i j‖ ≤ c
  potential : PotentialEntryConditions D R Y.assembly Y.coupling (InRowRange Y.rows)
  pairing : PairingConditions D R Y.assembly Y.coupling.pairing (InRowRange Y.rows)
  offModes : IsOffModeCover D R Y.offModes
  exterior : IsExteriorCover D Y.exterior
  exteriorStretch : Real.sqrt (7 / 2) ≤ Y.exterior.charges.stretchConst
  farField : FarFieldConditions D Y.farField
  treeRows : TreeRowConditions D R e T Y.rows
  gaugeKeys : T.GaugeKeyConditions
  realKeys : T.RealKeyConditions
  gaugeTransport : T.GaugeRowTransport Y.rows.rowVec

variable {L : Axes D R} {w : Tables L} {s : Seeds D R T} {rank : Fin D.mesh.count → ℕ}
variable {F : AssemblyRows.WeightFactors (decodeEntries L w s).assembly rank}
variable {treeRows rangeWidth : Fin D.mesh.count → ℕ} {total treeWidth nulls : ℕ}

/-- Assemble the paper's predicates on one instance. The elimination residual
uses the same finite cell forms as the signed tree, and both row comparisons
use the same enumeration of the row-range columns. -/
theorem entryConditions_of_checks
    {columns : ∀ K, AssemblyElimination.RangeColumn T K ≃ Fin (rangeWidth K)}
    {tree : SignedTree.LeafLayout T treeRows total treeWidth nulls}
    {raw : SignedTree.LeafTables R treeRows total treeWidth nulls}
    {energy : ∀ K, CellEnergyTables D K}
    (inst : Instance.IsRowInstance D τ)
    (companion : CompanionConditions (decodeEntries L w s) e)
    (check : EntryChecks L w s F)
    (functions : AssemblyRows.RowFunctionalInputs (decodeEntries L w s).assembly
      (decodeEntries L w s).coupling)
    {crossDegree : Fin D.mesh.count → ℕ}
    (crossBounds : AssemblyRows.CrossDegreeBounds (decodeEntries L w s).assembly crossDegree)
    (cross : AssemblyRows.BandCrossChecks crossBounds (bandFields L w))
    {projected : TailProjectionTables (decodeEntries L w s).assembly}
    (tail : TailProjectionChecks crossBounds projected)
    (actuator : AssemblyRows.ActuatorQuadratureMatches (decodeEntries L w s).assembly)
    (rowMap : AssemblyRows.FiniteRowMapChecks crossBounds (fun K => (energy K).basis)
      s.rows rangeWidth columns)
    (hTree : raw.Matches tree) (hEnergy : ∀ K, (energy K).Matches R)
    (elimination : EliminationChecks L w s columns tree raw energy) :
    CellLayerEntryConditions D R T e (decodeEntries L w s) where
  charges_regular := companion.charges
  leaves := companion.leaves
  potential := companion.potential
  pairing := companion.pairing
  rows := check.row_conditions inst
  row_functionals := AssemblyRows.rowFunctionalConditions_of_checks functions
    (AssemblyRows.rowMapChecks_of_finite inst.values.mesh_valid functions.cell_conditions
      (fun K => (hEnergy K).basis) (fun K => (hEnergy K).degree) actuator rowMap)
    (AssemblyRows.rowBand_of_crossChecks
      (fun K => bandFields_matches L w s.actuatorModel K (D.mesh.band K))
      inst.values.mesh_valid cross)
    (row_tail_of_bulk (bulkTailMatches_of_projectionChecks inst.values.mesh_valid tail))
  tails := check.tail_conditions functions.cell_conditions
  top_block := fun K ι x _ => top_block L w s K ι x
  elimination := elimination_of_checks inst.values.mesh_valid functions.cell_conditions hTree hEnergy elimination
  rows_gauge_blind := check.rows_gauge_blind
  rows_head_blind := check.rows_head_blind functions.cell_conditions
  pressure_blind := check.pressure_blind
  off_mode_cover := companion.offModes
  exterior_cover := companion.exterior
  exterior_stretch_const := companion.exteriorStretch
  far_field_given := companion.farField
  tree_rows := companion.treeRows
  gauge_keys := companion.gaugeKeys
  real_keys := companion.realKeys
  gauge_transport := companion.gaugeTransport

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
