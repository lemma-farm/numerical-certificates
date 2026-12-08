import Translation.PinFourier
import Translation.AssemblyRowFunctionalBudgets

namespace AlpogeBuckmaster.Translation.PinFourier
open Breakdown Breakdown.CertCell FourierReference
open Breakdown.CellCert.CellAnalysis (CellBox)
open AssemblyRows (WeakMargins StrictMargins)
open private memberMargin of_memberMargin from Translation.AssemblyRowFunctionalBudgets
open Classical
noncomputable section

/-- The exact decoder for the pin branch of the surrogate profile. -/
def pinProfile (D : CellLayerData k C nE nM) (_K : Fin D.mesh.count) (i : Fin k)
    (ι : Harmonic) (p : ℝ × ℝ) (a b : Fin 3) : ℂ :=
  cellCoefficient (D.pinValues i) D.mesh.box D.azimuthOrder ι p a b

theorem pinProfile_eval {D : CellLayerData k C nE nM} (inst : Instance.IsPinInstance D)
    (K : Fin D.mesh.count) (i : Fin k) (ι : Harmonic) (p : ℝ × ℝ)
    (hp : p ∈ (D.mesh.box K).rect) (a b : Fin 3) :
    pinProfile D K i ι p a b = CellCalculus.gradAt D.azimuthOrder ι (D.cert.pin i) a b p :=
  (gradAt_eq inst K i ι p hp a b).symm

private def allEntries (F : CellMatField count) : Finset (Entry count) :=
  Finset.univ.sigma F.labels

private theorem entries_subset (F : CellMatField count) (box : Fin count → CellBox) (p : ℝ × ℝ) :
    entries F box p ⊆ allEntries F := by
  intro e he
  exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (Finset.mem_sigma.mp he).2⟩

/-- A finite spectrum independent of position, including the reflected real
projection and the angular shifts at zero radius. -/
def spectrum (F : CellMatField count) (m : ℕ) : Finset Harmonic :=
  let axes := allEntries F ×ˢ (Finset.univ : Finset SpinIndex)
  let freqs := ((allEntries F).image (fun e => labelHarmonic m e.2)) ∪ axes.image axisHarmonic
  freqs.biUnion (fun ξ => {ξ, -ξ})

theorem coefficient_zero_outside {F : CellMatField count} {m : ℕ} {ι : Harmonic}
    (box : Fin count → CellBox) (p : ℝ × ℝ) (a b : Fin 3)
    (h : labelHarmonic m ι ∉ spectrum F m) :
    cellCoefficient F box m ι p a b = 0 := by
  have zero (η : Harmonic) (c : ℂ)
      (hη : η ∈ ((allEntries F).image (fun e => labelHarmonic m e.2)) ∪
        (allEntries F ×ˢ (Finset.univ : Finset SpinIndex)).image axisHarmonic) :
      halfProject (labelHarmonic m ι) η c = 0 := by
    have ne : labelHarmonic m ι ≠ η := fun he => h (he ▸
      (Finset.mem_biUnion.mpr ⟨η, hη, Finset.mem_insert_self _ _⟩ : η ∈ spectrum F m))
    have neg : labelHarmonic m ι ≠ -η := fun he => h (he ▸
      (Finset.mem_biUnion.mpr ⟨η, hη, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩ :
        -η ∈ spectrum F m))
    simp [halfProject, ne, neg]
  unfold cellCoefficient
  split_ifs
  · apply Finset.sum_eq_zero
    intro e he
    exact zero _ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨entries_subset F box p (Finset.mem_product.mp he).1, Finset.mem_univ _⟩)))
  · apply Finset.sum_eq_zero
    intro e he
    exact zero _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (entries_subset F box p he)))

def zeroExtendedProfile (D : CellLayerData k C nE nM) (labels : Finset Harmonic)
    (table : Fin D.mesh.count → Fin k → labels → ℝ × ℝ → Fin 3 → Fin 3 → ℂ)
    (K : Fin D.mesh.count) (i : Fin k) (ι : Harmonic) (p : ℝ × ℝ) (a b : Fin 3) : ℂ :=
  if h : ι ∈ labels then table K i ⟨ι,h⟩ p a b else 0

/-- The table is tested only at its finitely many lattice labels. The
spectrum check accounts for all contributing cell and axis modes. -/
structure FiniteProfileChecks (D : CellLayerData k C nE nM) (labels : Finset Harmonic)
    (table : Fin D.mesh.count → Fin k → labels → ℝ × ℝ → Fin 3 → Fin 3 → ℂ) : Prop where
  coverage : ∀ i, StrictMargins (fun ξ : spectrum (D.pinValues i) D.azimuthOrder =>
    memberMargin (IsLatticeHarmonic D.azimuthOrder ξ.1 → ξ.1 ∈ labels.image (labelHarmonic D.azimuthOrder)))
  sample : ∀ K i ι p, p ∈ (D.mesh.box K).rect → ∀ a b, WeakMargins (fun _ : Fin 1 =>
    -‖table K i ι p a b - pinProfile D K i ι.1 p a b‖ ^ 2)

theorem FiniteProfileChecks.sound {D : CellLayerData k C nE nM} {labels : Finset Harmonic}
    {table : Fin D.mesh.count → Fin k → labels → ℝ × ℝ → Fin 3 → Fin 3 → ℂ}
    (h : FiniteProfileChecks D labels table) (inst : Instance.IsPinInstance D) (order : D.azimuthOrder ≠ 0)
    (K : Fin D.mesh.count) (i : Fin k) (ι : Harmonic) (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect)
    (a b : Fin 3) :
    zeroExtendedProfile D labels table K i ι p a b = CellCalculus.gradAt D.azimuthOrder ι (D.cert.pin i) a b p := by
  rw [gradAt_eq inst K i ι p hp a b, zeroExtendedProfile]
  by_cases hi : ι ∈ labels
  · rw [dite_eq_left hi]
    let test := (h.sample K i ⟨ι, hi⟩ p hp a b).nonneg 0
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (neg_nonneg.mp test) (sq_nonneg _))))
  · rw [dite_eq_right hi]
    symm
    apply coefficient_zero_outside
    intro hξ
    have covered := of_memberMargin ((h.coverage i).pos ⟨_, hξ⟩)
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp (covered ⟨ι, rfl⟩)
    exact hi (labelHarmonic_injective order eq ▸ hj)

end
end AlpogeBuckmaster.Translation.PinFourier
