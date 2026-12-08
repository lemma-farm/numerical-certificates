import Translation.AssemblyPotentialCover
import Translation.AssemblyPotentialRegion

namespace AlpogeBuckmaster.Translation.AssemblyPotential
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis Assembly CellCalculus
open AssemblyRows (WeakMargins StrictMargins)
open Classical
open private gradCost from Translation.AssemblyPotentialLocal
open private of_memberMargin from Translation.AssemblyRowFunctionalBudgets

noncomputable section
variable {D : CellLayerData k C nE nM} {R : CellCalculusEntry D}

def coupledLabels (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) {V : Type} (q : PotentialData V) :
    Finset (ℤ × ℤ) :=
  ((D.mesh.resolved K) ×ˢ q.harmonicLabels).image (fun x => x.1 - x.2)

theorem mem_coupledLabels (K : Fin D.mesh.count) {V : Type} (q : PotentialData V) (ι : ℤ × ℤ) :
    ι ∈ coupledLabels D K q ↔ ∃ ι₀ ∈ D.mesh.resolved K, ι₀ - ι ∈ q.harmonicLabels := by
  unfold coupledLabels
  constructor
  · intro h
    obtain ⟨⟨j, α⟩, hm, he⟩ := Finset.mem_image.mp h
    obtain ⟨hj, ha⟩ := Finset.mem_product.mp hm
    subst ι
    exact ⟨j, hj, by simpa only [sub_sub_cancel] using ha⟩
  · rintro ⟨j, hj, ha⟩
    exact Finset.mem_image.mpr ⟨(j, j - ι), Finset.mem_product.mpr ⟨hj, ha⟩, sub_sub_cancel j ι⟩

def creditSupport (R : CellCalculusEntry D) (creditLabel : Fin R.creditCount → ℤ × ℤ) : Finset (ℤ × ℤ) :=
  Finset.univ.biUnion (fun j => {creditLabel j, -creditLabel j})

def exteriorSupport (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (creditLabel : Fin R.creditCount → ℤ × ℤ) (K : Fin D.mesh.count) : Finset (ℤ × ℤ) :=
  let q := P.potential K
  ((Finset.univ.biUnion q.groupPartners) ∪ (A.blocks K).leakModes ∪ R.pairSlackLabels K ∪
    coupledLabels D K q ∪ creditSupport R creditLabel).filter
      (fun ι => ι ∉ D.mesh.resolved K ∧ ι ∉ D.mesh.band K)

def exteriorCurl (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let q := P.potential K
  let b := A.blocks K
  (∑ i, if ι ∈ q.groupPartners i then q.groupStrain i / q.groupBalance i else 0) +
    (if ι ∈ b.leakModes then b.leakCurl ι else 0) +
    (if ∃ j ∈ D.mesh.resolved K, j - ι ∈ q.harmonicLabels then localCurl q ι + q.highStrain / q.youngCurl else 0)

def exteriorGrad (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) : ℝ :=
  let q := P.potential K
  let b := A.blocks K
  (∑ i, if ι ∈ q.groupPartners i then q.groupKappa i / 2 * q.length * q.groupGrad i / q.groupBalance i else 0) +
    (if ι ∈ b.leakModes then b.leakStrain ι else 0) +
    (if ι ∈ R.pairSlackLabels K then R.pairSlackWeight K ι else 0) +
    (if ∃ j ∈ D.mesh.resolved K, j - ι ∈ q.harmonicLabels
      then gradCost * (localGrad q ι * q.epsLength + q.highGrad / q.youngVel) else 0)

def exteriorVel (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (K : Fin D.mesh.count) (ι : ℤ × ℤ) (p : ℝ × ℝ) : ℝ :=
  let q := P.potential K
  let b := A.blocks K
  (∑ i, if ι ∈ q.groupPartners i then q.groupKappa i / 2 * q.groupGrad i / (q.length * q.groupBalance i) else 0) +
    (if ι ∈ b.leakModes then b.leakVel ι else 0) +
    (if ∃ j ∈ D.mesh.resolved K, j - ι ∈ q.harmonicLabels
      then gradCost * (localGrad q ι / q.length + q.highGrad / q.youngStrain) else 0) +
    creditVelDemand D R K ι p

private theorem labelHarmonic_neg (m : ℕ) (ι : ℤ × ℤ) : labelHarmonic m (-ι) = -labelHarmonic m ι := by
  apply Prod.ext
  · simp [labelHarmonic, labelTime]
    ring
  · simp [labelHarmonic, labelAzimuth]

private theorem creditVelDemand_off {A : AssemblyEntry D R} {P : CouplingEntries D R}
    {creditLabel : Fin R.creditCount → ℤ × ℤ} (cover : CoverChecks A P creditLabel) (m : 1 ≤ D.azimuthOrder)
    {K : Fin D.mesh.count} {ι : ℤ × ℤ} (h : ι ∉ creditSupport R creditLabel) (p : ℝ × ℝ) :
    creditVelDemand D R K ι p = 0 := by
  unfold creditVelDemand
  apply Finset.sum_eq_zero
  intro j _
  have keyEq : labelHarmonic D.azimuthOrder (creditLabel j) = flipLabel (R.creditPatch j).label := by
    exact (of_memberMargin (cover.creditKey.pos j)).1
  have inject := FourierReference.labelHarmonic_injective (by omega : D.azimuthOrder ≠ 0)
  have off : ¬ (labelHarmonic D.azimuthOrder ι = flipLabel (R.creditPatch j).label ∨
      labelHarmonic D.azimuthOrder ι = -(flipLabel (R.creditPatch j).label)) := by
    intro hit
    apply h
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rcases hit with hit | hit
    · have eq : ι = creditLabel j := inject (hit.trans keyEq.symm)
      rw [eq]
      exact Finset.mem_insert_self _ _
    · have eq : ι = -creditLabel j := inject (by rw [labelHarmonic_neg, keyEq]; exact hit)
      rw [eq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp [off]

/-- The interior-exterior charges have finite active support. Outside that
support only the uncharged signs of the three entry values are checked. -/
structure ExteriorChecks (A : AssemblyEntry D R) (P : CouplingEntries D R)
    (creditLabel : Fin R.creditCount → ℤ × ℤ) : Prop where
  charged : ∀ K (ι : exteriorSupport A P creditLabel K), ∀ p ∈ (D.mesh.box K).rect,
    let r := R.entryCharges K ι.1
    WeakMargins (![r.curlCharge p - exteriorCurl A P K ι.1, r.gradCharge p - exteriorGrad A P K ι.1,
      r.velCharge p - exteriorVel A P K ι.1 p] : Fin 3 → ℝ)
  uncharged : ∀ K ι, ι ∉ D.mesh.resolved K → ι ∉ D.mesh.band K → ι ∉ exteriorSupport A P creditLabel K →
    ∀ p ∈ (D.mesh.box K).rect,
      let r := R.entryCharges K ι
      WeakMargins (![r.curlCharge p, r.gradCharge p, r.velCharge p] : Fin 3 → ℝ)

theorem ExteriorChecks.sound {A : AssemblyEntry D R} {P : CouplingEntries D R}
    {creditLabel : Fin R.creditCount → ℤ × ℤ} (h : ExteriorChecks A P creditLabel)
    (cover : CoverChecks A P creditLabel) (m : 1 ≤ D.azimuthOrder) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (hr : ι ∉ D.mesh.resolved K) (hb : ι ∉ D.mesh.band K) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    let r := R.entryCharges K ι
    exteriorCurl A P K ι ≤ r.curlCharge p ∧ exteriorGrad A P K ι ≤ r.gradCharge p ∧
      exteriorVel A P K ι p ≤ r.velCharge p := by
  intro r
  by_cases hm : ι ∈ exteriorSupport A P creditLabel K
  · have check := h.charged K ⟨ι, hm⟩ p hp
    exact ⟨sub_nonneg.mp (check.nonneg 0), sub_nonneg.mp (check.nonneg 1), sub_nonneg.mp (check.nonneg 2)⟩
  · have no (g : Fin (P.potential K).groupCount) : ι ∉ (P.potential K).groupPartners g := by
      intro hg
      apply hm
      refine Finset.mem_filter.mpr ⟨?_, hr, hb⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ _, hg⟩))))
    have leak : ι ∉ (A.blocks K).leakModes := by
      intro hl
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hl))), hr, hb⟩)
    have slack : ι ∉ R.pairSlackLabels K := by
      intro hs
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hs)), hr, hb⟩)
    have coupled : ¬ ∃ j ∈ D.mesh.resolved K, j - ι ∈ (P.potential K).harmonicLabels := by
      intro hc
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _
        ((mem_coupledLabels K (P.potential K) ι).mpr hc)), hr, hb⟩)
    have credit : ι ∉ creditSupport R creditLabel := by
      intro hc
      exact hm (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hc, hr, hb⟩)
    have check := h.uncharged K ι hr hb hm p hp
    simpa [exteriorCurl, exteriorGrad, exteriorVel, no, leak, slack, coupled, creditVelDemand_off cover m credit]
      using And.intro (check.nonneg 0) (And.intro (check.nonneg 1) (check.nonneg 2))

end
end AlpogeBuckmaster.Translation.AssemblyPotential
