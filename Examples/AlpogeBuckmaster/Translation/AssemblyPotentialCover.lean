import Translation.AssemblyPotentialLocal
import Translation.FourierReference

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown.CertCell Assembly CellCalculus
open AssemblyRows (WeakMargins StrictMargins)
open Classical
open private memberMargin of_memberMargin from Translation.AssemblyRowFunctionalBudgets

noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

def modelSupport (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) : Finset (ℤ × ℤ) :=
  D.model.velocity.labels K ∪ D.model.vorticity.labels K ∪ D.model.strain.labels K ∪ D.model.vorticityGrad.labels K

theorem modelLabels_subset (K : Fin D.mesh.count) : modelLabels D K ⊆ modelSupport D K := by
  unfold modelLabels modelSupport
  exact Finset.filter_subset _ _

def projectedPair (K : Fin D.mesh.count) (i j : CellVars D R K) : Prop :=
  ∃ d d' : CellVar D.mesh K (R.layouts K),
    i = Sum.inl (Sum.inl d) ∧ j = Sum.inl (Sum.inl d') ∧ d.1 = d'.1 ∧
      isPressureDatum ((R.layouts K).layout d.1.1) d.2 = false ∧
      isPressureDatum ((R.layouts K).layout d'.1.1) d'.2 = false

/-- Finite mesh, group, and harmonic membership tests on the existing entry.
The model support is the union of its four declared polynomial supports. -/
structure CoverChecks (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (creditLabel : Fin R.creditCount → ℤ × ℤ) : Prop where
  leak : ∀ K, StrictMargins (fun ι : (A.blocks K).leakModes =>
    memberMargin (ι.1 ∉ D.mesh.resolved K ∧ ι.1 ∉ D.mesh.band K))
  partners : ∀ K i, StrictMargins (fun ι : (P.potential K).groupPartners i =>
    memberMargin (ι.1 ∉ D.mesh.resolved K ∧ ι.1 ∉ D.mesh.band K))
  groupLink : ∀ K, StrictMargins (fun pair : D.mesh.resolved K × modelSupport D K =>
    let ι := pair.1.1
    let α := pair.2.1
    memberMargin (ι - α ∈ D.mesh.resolved K ∨ ι - α ∈ D.mesh.band K ∨
      ∃ i, ι ∈ (P.potential K).groupModes i ∧ ι - α ∈ (P.potential K).groupPartners i ∧
        -α ∈ (P.potential K).groupHarmonics i))
  groupLabels : ∀ K i, StrictMargins (fun β : (P.potential K).groupHarmonics i =>
    memberMargin (-β.1 ∈ (P.potential K).harmonicLabels))
  groupUnique : ∀ K i j, StrictMargins (fun β : (P.potential K).groupHarmonics i =>
    memberMargin (β.1 ∉ (P.potential K).groupHarmonics j ∨ i = j))
  given : ∀ K, StrictMargins (fun α : (P.potential K).harmonicLabels =>
    memberMargin (labelHarmonic D.azimuthOrder α.1 ∈ D.givenLabels))
  givenComplete : ∀ K, StrictMargins (fun β : D.givenLabels =>
    memberMargin (β.1 ∈ (P.potential K).harmonicLabels.image (labelHarmonic D.azimuthOrder)))
  model : ∀ K, StrictMargins (fun α : modelSupport D K =>
    memberMargin (α.1 ∈ (P.potential K).harmonicLabels))
  creditKey : StrictMargins (fun j => memberMargin
    (labelHarmonic D.azimuthOrder (creditLabel j) = flipLabel (R.creditPatch j).label ∧
      (R.creditPatch j).label ≠ 0))
  creditCut : ∀ K j, StrictMargins (fun ι : (D.mesh.resolved K ∪ D.mesh.band K : Finset (ℤ × ℤ)) =>
    memberMargin (labelHarmonic D.azimuthOrder ι.1 ≠ flipLabel (R.creditPatch j).label ∧
      labelHarmonic D.azimuthOrder ι.1 ≠ -(flipLabel (R.creditPatch j).label)))
  projection : ∀ K, WeakMargins (fun ij : CellVars D R K × CellVars D R K =>
    if projectedPair (R := R) K ij.1 ij.2 then 0 else -‖(P.potential K).bandProjection ij.1 ij.2‖ ^ 2)

namespace CoverChecks

variable {A : AssemblyEntry D R} {P : CouplingEntries D R} {creditLabel : Fin R.creditCount → ℤ × ℤ}
variable (h : CoverChecks A P creditLabel)
include h

theorem leak_unresolved (K : Fin D.mesh.count) (ι : (A.blocks K).leakModes) :
    ι.1 ∉ D.mesh.resolved K :=
  (of_memberMargin ((h.leak K).pos ι)).1

theorem leak_not_band (K : Fin D.mesh.count) : Disjoint (A.blocks K).leakModes (D.mesh.band K) :=
  Finset.disjoint_left.mpr fun ι hl hb => (of_memberMargin ((h.leak K).pos ⟨ι, hl⟩)).2 hb

theorem partners_unresolved (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount) :
    Disjoint ((P.potential K).groupPartners i) (D.mesh.resolved K) :=
  Finset.disjoint_left.mpr fun ι hl hr => (of_memberMargin ((h.partners K i).pos ⟨ι, hl⟩)).1 hr

theorem partners_not_band (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount) :
    Disjoint ((P.potential K).groupPartners i) (D.mesh.band K) :=
  Finset.disjoint_left.mpr fun ι hl hb => (of_memberMargin ((h.partners K i).pos ⟨ι, hl⟩)).2 hb

theorem group_link (K : Fin D.mesh.count) (ι : D.mesh.resolved K) {α : ℤ × ℤ}
    (ha : α ∈ modelLabels D K) (hr : ι.1 - α ∉ D.mesh.resolved K) (hb : ι.1 - α ∉ D.mesh.band K) :
    ∃ i, ι.1 ∈ (P.potential K).groupModes i ∧ ι.1 - α ∈ (P.potential K).groupPartners i ∧
      -α ∈ (P.potential K).groupHarmonics i :=
  ((of_memberMargin ((h.groupLink K).pos (ι, ⟨α, modelLabels_subset K ha⟩))).resolve_left hr).resolve_left hb

theorem groups_cover (K : Fin D.mesh.count) (ι : D.mesh.resolved K) (ι' : ℤ × ℤ)
    (hr : ι' ∉ D.mesh.resolved K) (hb : ι' ∉ D.mesh.band K) (ha : ι.1 - ι' ∈ modelLabels D K) :
    ∃ i, ι.1 ∈ (P.potential K).groupModes i ∧ ι' ∈ (P.potential K).groupPartners i := by
  obtain ⟨i, hi, hp, _⟩ := h.group_link K ι ha (by simpa only [sub_sub_cancel] using hr)
    (by simpa only [sub_sub_cancel] using hb)
  exact ⟨i, hi, by simpa only [sub_sub_cancel] using hp⟩

theorem group_in_labels (K : Fin D.mesh.count) (i : Fin (P.potential K).groupCount)
    (β : (P.potential K).groupHarmonics i) : -β.1 ∈ (P.potential K).harmonicLabels :=
  of_memberMargin ((h.groupLabels K i).pos β)

theorem group_disjoint (K : Fin D.mesh.count) (i j : Fin (P.potential K).groupCount)
    (β : (P.potential K).groupHarmonics i) (hj : β.1 ∈ (P.potential K).groupHarmonics j) : i = j :=
  (of_memberMargin ((h.groupUnique K i j).pos β)).resolve_left (not_not_intro hj)

theorem labels_iff (m : 1 ≤ D.azimuthOrder) (K : Fin D.mesh.count) (α : ℤ × ℤ) :
    α ∈ (P.potential K).harmonicLabels ↔ labelHarmonic D.azimuthOrder α ∈ D.givenLabels := by
  constructor
  · intro hα
    exact of_memberMargin ((h.given K).pos ⟨α, hα⟩)
  · intro hα
    have hi := of_memberMargin ((h.givenComplete K).pos ⟨_, hα⟩)
    obtain ⟨β, hβ, eq⟩ := Finset.mem_image.mp hi
    exact FourierReference.labelHarmonic_injective (by omega : D.azimuthOrder ≠ 0) eq ▸ hβ

theorem model_subset (K : Fin D.mesh.count) :
    modelSupport D K ⊆ (P.potential K).harmonicLabels :=
  fun α ha => of_memberMargin ((h.model K).pos ⟨α, ha⟩)

theorem credit_lattice (j : Fin R.creditCount) :
    IsLatticeHarmonic D.azimuthOrder (flipLabel (R.creditPatch j).label) :=
  ⟨creditLabel j, (of_memberMargin (h.creditKey.pos j)).1⟩

theorem credit_label_ne (j : Fin R.creditCount) : (R.creditPatch j).label ≠ 0 :=
  (of_memberMargin (h.creditKey.pos j)).2

theorem credit_deactivated (K : Fin D.mesh.count) (j : Fin R.creditCount) (ι : ℤ × ℤ)
    (hit : labelHarmonic D.azimuthOrder ι = flipLabel (R.creditPatch j).label ∨
      labelHarmonic D.azimuthOrder ι = -(flipLabel (R.creditPatch j).label)) :
    ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K := by
  have off : ι ∉ D.mesh.resolved K ∪ D.mesh.band K := by
    intro hm
    obtain ⟨hpos, hneg⟩ := of_memberMargin ((h.creditCut K j).pos ⟨ι, hm⟩)
    exact hit.elim hpos hneg
  simpa only [Finset.mem_union, not_or] using off

theorem projection_block (K : Fin D.mesh.count) (i j : CellVars D R K)
    (hn : (P.potential K).bandProjection i j ≠ 0) : projectedPair K i j := by
  classical
  by_contra no
  have nonneg := (h.projection K).nonneg (i, j)
  simp only [ite_eq_right no] at nonneg
  exact hn (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp nonneg) (sq_nonneg _))))

end CoverChecks
end
end AlpogeBuckmaster.Translation.AssemblyPotential
