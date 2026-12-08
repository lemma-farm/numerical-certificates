import Translation.AssemblyCellLayerElimination
import Translation.AssemblyRowMapQuadrature
import Translation.AssemblyRowActuatorModel
import Translation.AssemblyRowBand
import Translation.AssemblyCellLayerProjectionReplay
import Translation.AssemblyPotentialNative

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
  potential : AssemblyPotential.EntryReplay Y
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

theorem decoded_actuatorQuadratureMatches (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (mesh : IsCellMesh D.mesh) (order : D.azimuthOrder ≠ 0) :
    AssemblyRows.ActuatorQuadratureMatches (decodeEntries L w s).assembly :=
  AssemblyRows.actuatorQuadratureMatches_of_cellModel mesh order s.actuatorClosed (fun _ => rfl)

theorem decoded_actuatorModel_regular (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    (mesh : IsCellMesh D.mesh) (order : D.azimuthOrder ≠ 0) :
    let A := (decodeEntries L w s).assembly
    ∀ K l ι c,
      AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c)
        (volume.restrict (D.mesh.box K).rect) ∧
      IntegrableOn (fun p => p.1 * ‖labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c‖ ^ 2)
        (D.mesh.box K).rect :=
  AssemblyRows.actuator_model_regular_of_matches (decoded_actuatorQuadratureMatches L w s mesh order)
    (AssemblyRows.cellActuatorModel_outside D)

/-- The row map of the decoded entries uses its installed actuator table. -/
theorem rowMapChecks_of_decoded_finite (L : Axes D R) (w : Tables L) (s : Seeds D R T)
    {degree count width : Fin D.mesh.count → ℕ}
    {degrees : AssemblyRows.CrossDegreeBounds (decodeEntries L w s).assembly degree}
    {basis : ∀ K, EnergyLeaf.BasisTables (count K)}
    {columns : ∀ K, AssemblyElimination.RangeColumn T K ≃ Fin (width K)}
    (mesh : IsCellMesh D.mesh) (order : D.azimuthOrder ≠ 0)
    (cell : CellCalculusConditions D R)
    (basisMatches : ∀ K, (basis K).Matches (R.layouts K).bases)
    (basisDegree : ∀ K (ι : D.mesh.resolved K), ((R.layouts K).layout ι.1).degCoef < count K)
    (check : AssemblyRows.FiniteRowMapChecks degrees basis s.rows width columns) :
    AssemblyRows.RowMapChecks (decodeEntries L w s).assembly s.rows width columns :=
  AssemblyRows.rowMapChecks_of_finite mesh cell basisMatches basisDegree
    (decoded_actuatorQuadratureMatches L w s mesh order) check

/-- Assemble the paper's predicates on one instance. The elimination residual
uses the same finite cell forms as the signed tree, and both row comparisons
use the same enumeration of the row-range columns. -/
theorem entryConditions_of_bulkChecks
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
    (tail : BulkTailMatches L w s.actuatorModel)
    (rowMap : AssemblyRows.FiniteRowMapChecks crossBounds (fun K => (energy K).basis)
      s.rows rangeWidth columns)
    (hTree : raw.Matches tree) (hEnergy : ∀ K, (energy K).Matches R)
    (elimination : EliminationChecks L w s columns tree raw energy) :
    CellLayerEntryConditions D R T e (decodeEntries L w s) where
  charges_regular := companion.charges
  leaves := companion.leaves
  potential := companion.potential.sound (bandFields L w)
    (fun K => bandFields_matches L w s.actuatorModel K (D.mesh.band K))
  pairing := companion.pairing
  rows := check.row_conditions inst
  row_functionals := AssemblyRows.rowFunctionalConditions_of_checks functions
    (rowMapChecks_of_decoded_finite L w s inst.values.mesh_valid inst.values.azimuth_pos.ne'
      functions.cell_conditions (fun K => (hEnergy K).basis) (fun K => (hEnergy K).degree) rowMap)
    (AssemblyRows.rowBand_of_crossChecks
      (fun K => bandFields_matches L w s.actuatorModel K (D.mesh.band K))
      inst.values.mesh_valid cross)
    (row_tail_of_bulk tail)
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

/-- Replay the direct finite projection checks through the common bulk identity. -/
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
    (rowMap : AssemblyRows.FiniteRowMapChecks crossBounds (fun K => (energy K).basis)
      s.rows rangeWidth columns)
    (hTree : raw.Matches tree) (hEnergy : ∀ K, (energy K).Matches R)
    (elimination : EliminationChecks L w s columns tree raw energy) :
    CellLayerEntryConditions D R T e (decodeEntries L w s) :=
  entryConditions_of_bulkChecks inst companion check functions crossBounds cross
    (bulkTailMatches_of_projectionChecks inst.values.mesh_valid tail) rowMap hTree hEnergy elimination

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks
