import Auxiliary.AssemblyEliminationChecks

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Assembly
open NumericalCertificates RealNode
open AssemblyElimination (weakTable weakTable_nonneg positiveTable)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

private def marginTable {I : Type} [Fintype I] (f : I → ℝ) : Tensor (Vec (Fintype.card I)) :=
  fun o => f ((Fintype.equivFin I).symm (o 0))

def WeakMargins {I : Type} [Fintype I] (f : I → ℝ) : Prop :=
  ∀ xs, (weakTable (Fintype.card I)).premise.Mem (marginTable f) xs →
    (weakTable (Fintype.card I)).conclusion.Mem (marginTable f) xs

theorem WeakMargins.nonneg {I : Type} [Fintype I] {f : I → ℝ}
    (h : WeakMargins f) (i : I) : 0 ≤ f i := by
  have hp := weakTable_nonneg ⟨marginTable f, h⟩ (Fintype.equivFin I i)
  change 0 ≤ f ((Fintype.equivFin I).symm (Fintype.equivFin I i)) at hp
  simpa only [Equiv.symm_apply_apply] using hp

def StrictMargins {I : Type} [Fintype I] (f : I → ℝ) : Prop :=
  (positiveTable (Fintype.card I)).conclusion.Mem (marginTable f) .nil

theorem StrictMargins.pos {I : Type} [Fintype I] {f : I → ℝ}
    (h : StrictMargins f) (i : I) : 0 < f i := by
  have hp := h.1 (vecCoord (Fintype.equivFin I i))
  change 0 < f ((Fintype.equivFin I).symm (Fintype.equivFin I i)) at hp
  simpa only [Equiv.symm_apply_apply] using hp

open Classical in
def curlLeakDemand (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let B := A.blocks K
  let Q := P.potential K
  2 * B.deactCost * (∑ g, if ι ∈ Q.rowPartners g then Q.groupVel g ^ 2 else 0) +
    if ∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι ∈ Q.harmonicLabels then
      2 * B.errorCost * ((D.modelErrors K).velocity + (D.modelErrors K).velocityHigh) ^ 2
      + 2 * (B.longLowCost + B.longHighCost) * (R.long K).errVelocity ^ 2
    else 0

open Classical in
def velocityLeakDemand (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let B := A.blocks K
  let Q := P.potential K
  2 * B.deactCost * (∑ g, if ι ∈ Q.rowPartners g then Q.groupCurl g ^ 2 else 0) +
    if ∃ ι₀ ∈ D.mesh.tested K, ι₀ - ι ∈ Q.harmonicLabels then
      2 * B.errorCost * ((D.modelErrors K).vorticity + (D.modelErrors K).vorticityHigh) ^ 2
      + 2 * (B.longLowCost + B.longHighCost) * (R.long K).errVorticity ^ 2
    else 0

def curlRowDemand (A : AssemblyEntry D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let B := A.blocks K
  2 * B.errorCost * ((D.modelErrors K).velocity + (D.modelErrors K).velocityHigh) ^ 2
    + 2 * longSourceCost D R K B ι * (R.long K).errVelocity ^ 2

def velocityRowDemand (A : AssemblyEntry D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let B := A.blocks K
  2 * B.errorCost * ((D.modelErrors K).vorticity + (D.modelErrors K).vorticityHigh) ^ 2
    + 2 * longSourceCost D R K B ι * (R.long K).errVorticity ^ 2

def velocityBoxDemand (A : AssemblyEntry D R) (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  velocityRowDemand A K ι +
    if ι ∈ D.mesh.tested K then (A.blocks K).freqCost ι
      * (2 * Real.pi * (labelTime ι : ℝ) * (D.modelErrors K).periodInverse) ^ 2 else 0

def rowLeakBudget (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let B := A.blocks K
  B.leakWeight ι * (1 / B.errorCost + (if labelTime ι = 0 then 0 else 1 / B.freqCost ι)
    + ((activeGroups (P.potential K) ι).card : ℝ) / B.deactCost + longRowTerm D R K B ι
    + (if ι ∈ B.actuatorRows then 1 / B.actuatorCost else 0))

/-- All algebraic charges are checked against the actual row, model, and leaf tables. -/
structure RowBudgetChecks (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop where
  leakCurl : ∀ K, WeakMargins (fun ι : (A.blocks K).leakModes =>
    (A.blocks K).leakCurl ι.1 - curlLeakDemand A P K ι.1)
  leakVelocity : ∀ K, WeakMargins (fun ι : (A.blocks K).leakModes =>
    (A.blocks K).leakVel ι.1 - velocityLeakDemand A P K ι.1)
  actuatorCost : StrictMargins (fun K => (A.blocks K).actuatorCost)
  actuatorErr : WeakMargins (fun K => (A.blocks K).actuatorErr)
  actuatorKappa : WeakMargins (fun K => (A.blocks K).rowKappaCost -
    (A.blocks K).actuatorCost * (A.blocks K).actuatorErr)
  pairSlack : ∀ K, StrictMargins (fun ι : R.pairSlackLabels K => R.pairSlackWeight K ι.1)
  boxStrainPair : ∀ K, WeakMargins (fun ι : (D.mesh.resolved K ∩ R.pairSlackLabels K : Finset (ℤ × ℤ)) =>
    (R.leaves K).boxStrain ι.1 - R.pairSlackWeight K ι.1)
  costs : ∀ K, StrictMargins (![ (A.blocks K).errorCost, (A.blocks K).deactCost,
    (A.blocks K).longLowCost, (A.blocks K).longHighCost ] : Fin 4 → ℝ)
  frequency : ∀ K, StrictMargins (fun ι : D.mesh.tested K => (A.blocks K).freqCost ι.1)
  leakBudget : ∀ K, WeakMargins (fun ι : D.mesh.tested K => 1 - rowLeakBudget A P K ι.1)
  boxCurl : ∀ K, WeakMargins (fun ι : D.mesh.resolved K =>
    (R.leaves K).boxCurl ι.1 - curlRowDemand A K ι.1)
  boxVelocity : ∀ K, WeakMargins (fun ι : D.mesh.resolved K =>
    (R.leaves K).boxVelocity ι.1 - velocityBoxDemand A K ι.1)
  bandCurl : ∀ K, WeakMargins (fun ι : D.mesh.band K =>
    (A.blocks K).bandCurlAllowance ι.1 - curlRowDemand A K ι.1)
  bandVelocity : ∀ K, WeakMargins (fun ι : D.mesh.band K =>
    (A.blocks K).bandVelAllowance ι.1 - velocityRowDemand A K ι.1)

open Classical in
private def memberMargin (p : Prop) : ℝ := if p then 1 else 0

private theorem of_memberMargin {p : Prop} (h : 0 < memberMargin p) : p := by
  classical
  by_contra hn
  simp [memberMargin, hn] at h

private def groupCoverMargin (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (label α : ℤ × ℤ) : ℝ :=
  memberMargin
    (label - α ∈ D.mesh.resolved K ∨ label - α ∈ D.mesh.band K ∨
      ∃ g, label - α ∈ (P.potential K).rowPartners g ∧ α ∈ (P.potential K).groupHarmonics g)

/-- Row coverage is checked over finite tested labels and harmonic offsets. -/
structure RowCoverChecks (A : AssemblyEntry D R) (P : CouplingEntries D R) : Prop where
  partners : ∀ K g, StrictMargins (fun ι : (P.potential K).rowPartners g =>
    memberMargin (ι.1 ∈ (A.blocks K).leakModes))
  harmonic : ∀ K, StrictMargins (fun pair : D.mesh.tested K × modelLabels D K =>
    groupCoverMargin P K pair.1.1 pair.2.1)
  sources : ∀ K, StrictMargins (fun ι : deactSources D K (P.potential K) =>
    memberMargin (ι.1 ∈ (A.blocks K).leakModes))

theorem RowCoverChecks.partners_leak {A : AssemblyEntry D R} {P : CouplingEntries D R}
    (h : RowCoverChecks A P) (K : Fin D.mesh.count) (g : Fin (P.potential K).groupCount) :
    (P.potential K).rowPartners g ⊆ (A.blocks K).leakModes := by
  intro ι hι
  exact of_memberMargin ((h.partners K g).pos ⟨ι, hι⟩)

theorem RowCoverChecks.sources_leak {A : AssemblyEntry D R} {P : CouplingEntries D R}
    (h : RowCoverChecks A P) (K : Fin D.mesh.count) :
    deactSources D K (P.potential K) ⊆ (A.blocks K).leakModes := by
  intro ι hι
  exact of_memberMargin ((h.sources K).pos ⟨ι, hι⟩)

theorem RowCoverChecks.rows_groups_cover {A : AssemblyEntry D R} {P : CouplingEntries D R}
    (h : RowCoverChecks A P) (K : Fin D.mesh.count) (ι : ℤ × ℤ) (hι : ι ∈ D.mesh.tested K)
    (ι' : ℤ × ℤ) (hr : ι' ∉ D.mesh.resolved K) (hb : ι' ∉ D.mesh.band K)
    (hα : ι - ι' ∈ modelLabels D K) :
    ∃ g, ι' ∈ (P.potential K).rowPartners g ∧ ι - ι' ∈ (P.potential K).groupHarmonics g := by
  have hc := (h.harmonic K).pos (⟨ι, hι⟩, ⟨ι - ι', hα⟩)
  unfold groupCoverMargin at hc
  have h' := of_memberMargin hc
  rw [sub_sub_cancel] at h'
  exact (h'.resolve_left hr).resolve_left hb

end
end AlpogeBuckmaster.Translation.AssemblyRows
