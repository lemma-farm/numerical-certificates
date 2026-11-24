import Translation.AssemblyCellLayerConditions
import Translation.AssemblyCellLayerResiduals
import Translation.CellReductionBasis
import Translation.CellCalculusRecordPins
import Translation.TreeCandidatePack

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode Breakdown.CertCell CellCalculus Assembly
open CellCalculusRecord (FiniteLayout project)
open CellCalculusRecord.FiniteLayout (basisDegree)
open AssemblyElimination
open TreeGauge (EntriesVanish)
noncomputable section
set_option maxRecDepth 2400
set_option maxHeartbeats 1200000

section
set_option hygiene false
variable {n width c e m extra : ℕ} {base : InstanceData.Reduction.Layout n width c e m}
local notation "P" => CellReduction.Data base extra
local notation "k" => InstanceData.Reduction.parameters base
local notation "S" => RowActuators.Layout.rowShift (InstanceData.Reduction.rowLayout base)

variable (l : FiniteLayout P S k) (domain : Region P [Vec k])
  (coef : CellReduction.CoefficientFields P S k) (charge : CellReduction.ChargeFields P)
  (radial height : (K : Fin n) → TensorMap [P] [EnergyLeaf.BasisCoefficients (basisDegree S K)])
  (v : (CellReduction.certificate base extra (CellReduction.reductionPrograms base extra l domain coef charge
    (CellReduction.canonicalBasisFields S radial height))).witness)

local notation "record" => l.forReduction base (CellReduction.reductionInput base extra)

variable (D : CellLayerData k (Fin c) e m) (same : (record).toLayout.mesh v.val = D.mesh)
local notation "Q" => (record).withCharges v.val D same
local notation "R" => (record).decodeWithPins v.val D same

theorem energyTables_match_withPins (K : Fin D.mesh.count) :
    ((record).energyTables radial height v.val D same K).Matches R := by
  have h := CellReduction.energyTables_match_of_witness l domain coef charge radial height v D same K
  exact ⟨h.basis, h.degree, h.localMatrix⟩

variable (t : TreeCandidate.Layout R) (code : TreeCandidate.Packed.Codes t)
  (treeInput : TensorMap [P] [TreeCandidate.Packed.Data t code])
local notation "data" => project treeInput v.val
local notation "rawTree" => TreeCandidate.Packed.tables t code data
local notation "T" => TreeCandidate.Packed.entry t code data
local notation "tree" => TreeCandidate.leafLayout t rawTree
local notation "raw" => TreeCandidate.leafTables t rawTree
local notation "energy" => fun K => (record).energyTables radial height v.val D same K

variable (L : Axes Q R) (codes : ∀ K, Codes (L.cell K)) (blockInput : TensorMap [P] [CVec (AssemblyCellBlocks.Packed.width L)])
  (s : Seeds Q R T)
local notation "W" => tables L codes blockInput v.val
local notation "Y" => decodeEntries L W s

/-- Use the checked basis, the leaf matrices, and the signed tree of the same
closed-pin (record). Each elimination residual is tested on its computed table. -/
theorem elimination_of_native
    {rangeWidth : Fin (Q).mesh.count → ℕ}
    (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (mesh : IsCellMesh (Q).mesh) (cell : CellCalculusConditions Q R)
    (inverse : ∀ K, EntriesVanish (rowInverseResidual L W K))
    (residual : ∀ K, ResidualChecks (eliminationTable L W s columns tree raw energy K)) :
    EliminationConditions Q R (Y).assembly (InRowRange (Y).rows) :=
  elimination_of_checks mesh cell (TreeCandidate.leafTables_matches t rawTree)
    (energyTables_match_withPins l domain coef charge radial height v D same)
    ⟨inverse, fun K => (residual K).checked⟩

/-- The entry tests use packed matrices and packed weight factors on the same
closed-pin record as the signed tree. -/
theorem entryConditions_of_native
    {rangeWidth rank crossDegree : Fin (Q).mesh.count → ℕ}
    (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (factorInput : TensorMap [P] [CVec (weightFactorWidth L rank)])
    (inst : Instance.IsRowInstance Q τ)
    (companion : CompanionConditions Y ε)
    (checks : EntryChecks L W s (weightFactors L rank factorInput v.val s W))
    (functions : AssemblyRows.RowFunctionalInputs (Y).assembly (Y).coupling)
    (crossBounds : AssemblyRows.CrossDegreeBounds (Y).assembly crossDegree)
    (cross : AssemblyRows.BandCrossChecks crossBounds (bandFields L W))
    {projected : TailProjectionTables (Y).assembly}
    (tail : TailProjectionChecks crossBounds projected)
    (rowMap : AssemblyRows.FiniteRowMapChecks crossBounds (fun K => (energy K).basis) s.rows rangeWidth columns)
    (inverse : ∀ K, EntriesVanish (rowInverseResidual L W K))
    (residual : ∀ K, ResidualChecks (eliminationTable L W s columns tree raw energy K)) :
    CellLayerEntryConditions Q R T ε Y :=
  entryConditions_of_checks inst companion checks functions crossBounds cross tail rowMap
    (TreeCandidate.leafTables_matches t rawTree)
    (energyTables_match_withPins l domain coef charge radial height v D same)
    ⟨inverse, fun K => (residual K).checked⟩

end
end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
