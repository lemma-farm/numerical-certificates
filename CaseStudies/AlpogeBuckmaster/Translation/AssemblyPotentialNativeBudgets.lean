import Translation.AssemblyPotentialNative
import Translation.AssemblyPotentialNativeCharges
import Translation.TreeCandidateRecord

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus
open NumericalCertificates AssemblyCellBlocks AssemblyElimination CellCalculusRecord
open AssemblyRows (WeakMargins)
open private labelVel_zero labelGrad_zero from Auxiliary.CellModelSplitZero
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculusEntry D}

/-- These tests concern the actual local scalars, group waves, inactive
labels and source coefficients of the shared coupling. -/
structure NativeBudgets (A : AssemblyEntry D R) (Q : CouplingEntries D R)
    (creditLabel : Fin R.creditCount → ℤ × ℤ) : Prop where
  localBudgets : LocalChecks A Q
  cover : CoverChecks A Q creditLabel
  waves : WaveChecks Q
  exterior : ExteriorChecks A Q creditLabel
  symmetric : ∀ K (α : D.model.strain.labels K), ∀ p ∈ (D.mesh.box K).rect,
    WeakMargins (fun ab : Fin 3 × Fin 3 =>
      -‖D.model.strain.planeValue D.mesh.box K α.1 ab.1 ab.2 p -
        D.model.strain.planeValue D.mesh.box K α.1 ab.2 ab.1 p‖ ^ 2)
  source : SourceChecks A Q

theorem NativeBudgets.checked {A : AssemblyEntry D R} {Q : CouplingEntries D R}
    {creditLabel : Fin R.creditCount → ℤ × ℤ} (b : NativeBudgets A Q creditLabel)
    (region : RegionChecks D) (long : ∀ K, ∃ cut, R.long K = CellModelSplit.zeroLong cut)
    (stretch : ∀ K ι, ι ∉ D.mesh.resolved K →
      Real.sqrt (7 / 2) ≤ (R.entryCharges K ι).stretchConst) :
    CoreChecks A Q creditLabel where
  localBudgets := b.localBudgets
  cover := b.cover
  waves := b.waves
  exterior := b.exterior
  region := region
  model :=
    { longVel := fun K _ _ _ _ => by
        apply weakMargins_of_nonneg
        intro i
        obtain ⟨cut, h⟩ := long K
        simp [h,CellModelSplit.zeroLong,labelVel_zero]
      longVort := fun K _ _ _ _ => by
        apply weakMargins_of_nonneg
        intro i
        obtain ⟨cut, h⟩ := long K
        simp [h,CellModelSplit.zeroLong,labelVel_zero]
      longStrain := fun K _ _ _ _ => by
        apply weakMargins_of_nonneg
        rintro ⟨i,j⟩
        obtain ⟨cut, h⟩ := long K
        simp [h,CellModelSplit.zeroLong,labelGrad_zero]
      longGrad := fun K _ _ _ _ => by
        apply weakMargins_of_nonneg
        rintro ⟨i,j⟩
        obtain ⟨cut, h⟩ := long K
        simp [h,CellModelSplit.zeroLong,labelGrad_zero]
      symmetric := b.symmetric }
  source := b.source
  stretch K ι h := weakMargins_of_nonneg fun _ => sub_nonneg.mpr (stretch K ι h)

namespace Packed

open AssemblyCellBlocks.Packed
open Breakdown.CellCert.GivenFields (ChartParams)
open TreeCandidate.Packed (creditIndex creditPatchWithPins_at)

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (d : CellLayerData k (Fin c) e m) (same : l.toLayout.mesh w = d.mesh)
local notation "D₀" => l.withCharges w d same
local notation "R₀" => l.decodeWithPins w d same

theorem long_zero (K : Fin d.mesh.count) :
    ∃ cut, (R₀).long K = CellModelSplit.zeroLong cut :=
  ⟨l.longCut (K.cast (congrArg CellMesh.count same).symm),
    ((l.fields w d same).toPaper_at D₀ same K).2.2.2.2.1⟩

private theorem resolved_at {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.resolved (K.cast (congrArg CellMesh.count same).symm) = N.resolved K := by
  subst M
  rfl

private theorem entryStretchOf {M : CellMesh} (f : Fields k M) (D : CellLayerData k C e m)
    (same : M = D.mesh) (K : Fin D.mesh.count) (ι : ℤ × ℤ) :
    ((f.toPaper D same).entryCharges K ι).stretchConst =
      (f.entryCharges (K.cast (congrArg CellMesh.count same).symm) ι).stretchConst := by
  subst M
  rfl

theorem stretch_of_table (bounds : (l.charges w).Checks (l.toLayout.mesh w).resolved)
    (K : Fin d.mesh.count) (ι : ℤ × ℤ) (h : ι ∉ d.mesh.resolved K) :
    Real.sqrt (7 / 2) ≤ ((R₀).entryCharges K ι).stretchConst := by
  let i := K.cast (congrArg CellMesh.count same).symm
  change Real.sqrt (7 / 2) ≤ (((l.fields w d same).toPaper D₀ same).entryCharges K ι).stretchConst
  rw [entryStretchOf (l.fields w d same) D₀ same K ι]
  exact (l.charges w).stretch_unresolved (l.toLayout.mesh w) bounds i ι
    (fun mem => h ((resolved_at same K) ▸ mem))

theorem credit_of_patch_checks (patches : ∀ j,
    CreditPatch.PlanarChecks ((l.patch j).tables w) ((l.patch j).creditData w)) :
    ∀ j, Bridge.IsCreditPatch ((R₀).creditPatch j) := by
  intro j
  rw [creditPatchWithPins_at l w d same j]
  exact (l.patch (creditIndex l w d same j)).valid w (patches _)

/-- The same finite entry-charge and credit views used by the cell record
supply the remaining potential tests of the shared decoded entries. -/
theorem entryReplay_of_checks {p : CellPlan n} (v : p.Inputs P l.rowCount k)
    (g : CoverViews P n e m ext) (weights : WeightEnclosure.Layout weightWidth c e m) (chart : ChartParams)
    (far : FarField.Layout ext n c e m) (farData : TensorMap [P] [ComplexNode.CVec ext])
    {T : TreeEntry D₀ R₀} (rows : RowEntry D₀ R₀ T)
    (closed : ∀ i, (d.actuatorValues i).IsConjugateClosed d.mesh.box)
    {width : Fin d.mesh.count → ℕ} {column : ∀ K, RangeColumn T K ≃ Fin (width K)}
    (mesh : IsCellMesh d.mesh) (model : InstanceModel.ModelFacts d)
    (bounds : (l.charges w).Checks (l.toLayout.mesh w).resolved) (mode : (l.charges w).ModeChecks)
    (region : RegionRows l w d same)
    (patches : ∀ j, CreditPatch.PlanarChecks ((l.patch j).tables w) ((l.patch j).creditData w)) :
    let Y := g.entries l w d same v weights chart far farData rows closed
    ∀ (moments : MomentViews P (p.axes l w d same) Y.coupling)
      (creditLabel : Fin (R₀).creditCount → ℤ × ℤ),
    NativeBudgets Y.assembly Y.coupling creditLabel →
    RangeMomentChecks Y.assembly Y.rows width column moments w →
    EntryReplay Y := by
  intro Y moments creditLabel budgets checked
  have sharedModel : InstanceModel.ModelFacts D₀ :=
    ⟨model.conjugate_closed,model.velocity_off_labels,model.vorticity_off_labels,
      model.strain_off_labels,model.vorticityGrad_off_labels⟩
  exact entryReplay l w d same v g weights chart far farData rows closed sharedModel
    (credit_of_patch_checks l w d same patches) moments creditLabel
    (budgets.checked (RegionRows.checked l w d same region mesh bounds mode) (long_zero l w d same)
      (stretch_of_table l w d same bounds)) checked

end Packed
end
end AlpogeBuckmaster.Translation.AssemblyPotential
