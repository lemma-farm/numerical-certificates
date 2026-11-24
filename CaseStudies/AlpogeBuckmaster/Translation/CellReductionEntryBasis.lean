import Translation.CellReductionInstalledTree
import Translation.AssemblyCellLayerNative

namespace AlpogeBuckmaster.Translation.CellReduction.CellLayout
open NumericalCertificates Breakdown.CertCell
open InstanceData.Reduction (Layout parameters)
open CellCalculusRecord (FiniteLayout)
open InstanceData.Reduction.Native (Sources entries replayData cellMesh)
noncomputable section
set_option hygiene false

variable {n width c e m extra : ℕ}
variable {s : Layout n width c e m} {record : Record s extra}
    {sources : Sources s (Data s extra)} (z : CellLayout s extra record sources)
variable (w : z.certificate.witness)
local notation "B" => entries s z.source z.input.shells z.input.offset w.val
local notation "layer₀" => replayData s z.source w.val z.input.reps B
local notation "meshEq" => cellMesh s z.source w.val z.input.reps B
set_option maxRecDepth 2800 in
set_option maxHeartbeats 1800000 in
/-- The checked basis from the cell branch is the one used by both assembly
row quadrature and the elimination energy term. -/
abbrev entryEnergyMatches (K : Fin (layer₀).mesh.count) :=
  AssemblyCellBlocks.Packed.energyTables_match_withPins (base := s) (extra := extra)
    (installedCosts s extra record) (parameterDomain (Data s extra) (parameters s))
    (resolvedCoefficientFields z.rows) (reductionChargeFields s extra)
    z.radial z.height (z.cellProgramPass w) layer₀ meshEq K

attribute [local irreducible] FiniteLayout.energyTables in
set_option maxRecDepth 2800 in
set_option maxHeartbeats 1800000 in
/-- The canonical energy tables use the exact native reduction record. -/
theorem entryNativeEnergyMatches (K : Fin (layer₀).mesh.count) :
    let l := z.source.cells.forReduction s z.source.reduction
    (l.energyTables z.radial z.height w.val layer₀ meshEq K).Matches
      (l.decodeWithPins w.val layer₀ meshEq) := by
  dsimp only
  have installed := z.entryEnergyMatches w K
  simp only [z.cellProgramPass_val] at installed
  simpa only [CellLayout.source, nativeInstalledSources, nativeSources, installedCellSources] using installed


local notation "entriesAt" x => entries s z.source z.input.shells z.input.offset x
local notation "layerAt" x => replayData s z.source x z.input.reps (entriesAt x)
local notation "meshAt" x => cellMesh s z.source x z.input.reps (entriesAt x)

set_option maxRecDepth 2800 in
set_option maxHeartbeats 1800000 in
/-- Reuse the installed energy checks when the entry witness reads the same
parent tensor. -/
theorem entryNativeEnergyMatchesAt (x : Tensor (Data s extra)) (same : w.val = x)
    (K : Fin (layerAt x).mesh.count) :
    let l := z.source.cells.forReduction s z.source.reduction
    (l.energyTables z.radial z.height x (layerAt x) (meshAt x) K).Matches
      (l.decodeWithPins x (layerAt x) (meshAt x)) := by
  subst x
  exact z.entryNativeEnergyMatches w K

end
end AlpogeBuckmaster.Translation.CellReduction.CellLayout
