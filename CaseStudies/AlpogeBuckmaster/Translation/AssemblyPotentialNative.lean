import Translation.AssemblyPotentialNativeMoments
import Translation.AssemblyCellCoverSources

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus
open NumericalCertificates AssemblyCellBlocks AssemblyElimination
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D} {T : TreeEntry D R}

/-- The remaining potential checks link the canonical coupling to its finite
density, port, and Gram tests and the existing model and credit proofs. -/
structure EntryReplay (Y : CellLayerEntries D R T) : Prop where
  canonical : Canonical Y.coupling
  model : InstanceModel.ModelFacts D
  credit : ∀ j, Bridge.IsCreditPatch (R.creditPatch j)
  checked : ∃ (P : TensorTy) (L : Axes D R) (w : Tensor P)
      (width : Fin D.mesh.count → ℕ) (column : ∀ K, RangeColumn T K ≃ Fin (width K))
      (v : MomentViews P L Y.coupling) (creditLabel : Fin R.creditCount → ℤ × ℤ),
    CoreChecks Y.assembly Y.coupling creditLabel ∧ RangeMomentChecks Y.assembly Y.rows width column v w

theorem EntryReplay.sound {Y : CellLayerEntries D R T} {degree : Fin D.mesh.count → ℕ}
    (h : EntryReplay Y)
    (fields : ∀ K, BandFields (CellVars D R K) (Y.assembly.blocks K).rowCount (degree K))
    (fieldMatch : ∀ K, (fields K).Matches (B := Y.assembly.blocks K) (D.mesh.box K) (D.mesh.band K)) :
    PotentialEntryConditions D R Y.assembly Y.coupling (InRowRange Y.rows) := by
  intro mesh cell
  obtain ⟨P,L,w,width,column,v,creditLabel,core,moments⟩ := h.checked
  obtain ⟨kept,port⟩ := moments.margins mesh cell
  exact entryConditions_of_margins Y.assembly Y.coupling (InRowRange Y.rows)
    core h.canonical h.model kept port fields fieldMatch h.credit mesh cell

namespace Packed

open CellCalculusRecord
open AssemblyCellBlocks.Packed
open Breakdown.CellCert.GivenFields (ChartParams)

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (d : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = d.mesh)
    {p : CellPlan n} (v : p.Inputs P l.rowCount k) (g : CoverViews P n e m ext)
    (weights : WeightEnclosure.Layout weightWidth c e m) (chart : ChartParams)
    (far : FarField.Layout ext n c e m) (farData : TensorMap [P] [ComplexNode.CVec ext])

local notation "D₀" => l.withCharges w d same
local notation "R₀" => l.decodeWithPins w d same

/-- All potential polynomial views and numeric tests refer to the entries
decoded by the common native cell, coupling, and exterior projections. -/
theorem entryReplay {T : TreeEntry D₀ R₀} (rows : RowEntry D₀ R₀ T)
    (closed : ∀ i, (d.actuatorValues i).IsConjugateClosed d.mesh.box)
    {width : Fin (D₀).mesh.count → ℕ} {column : ∀ K, RangeColumn T K ≃ Fin (width K)}
    (model : InstanceModel.ModelFacts D₀) (credit : ∀ j, Bridge.IsCreditPatch ((R₀).creditPatch j)) :
    let Y := g.entries l w d same v weights chart far farData rows closed
    ∀ (moments : MomentViews P (p.axes l w d same) Y.coupling)
      (creditLabel : Fin (R₀).creditCount → ℤ × ℤ),
    CoreChecks Y.assembly Y.coupling creditLabel →
    RangeMomentChecks Y.assembly Y.rows width column moments w →
    EntryReplay Y := by
  intro Y moments creditLabel core checks
  exact ⟨v.canonical l w d same, model, credit,
    ⟨P,p.axes l w d same,w,width,column,moments,creditLabel,core,checks⟩⟩

end Packed
end
end AlpogeBuckmaster.Translation.AssemblyPotential
