import Translation.PinFourierProfiles
import Translation.AssemblyRowCrossBounded

namespace AlpogeBuckmaster.Translation.PinFourier
open Breakdown Breakdown.CertCell FourierReference MeasureTheory
open Breakdown.CellCert.CellAnalysis (CellBox)
open Classical
noncomputable section

private theorem label_neg (m : ℕ) (ι : Harmonic) : labelHarmonic m (-ι) = -labelHarmonic m ι := by
  apply Prod.ext
  · simp [labelHarmonic, labelTime]
    ring
  · simp [labelHarmonic, labelAzimuth]

theorem cellCoefficient_offAxis (F : CellMatField count) (box : Fin count → CellBox) (m : ℕ)
    (closed : F.IsConjugateClosed box) (order : m ≠ 0) (ι : Harmonic) (p : ℝ × ℝ)
    (hr : 0 < p.1) (hz : 0 ≤ p.2) (a b : Fin 3) :
    cellCoefficient F box m ι p a b =
      ∑ K ∈ containing box p, if ι ∈ F.labels K then F.planeValue box K ι a b p else 0 := by
  rw [cellCoefficient, ite_eq_right hr.ne', entries, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro K _
  let f (ℓ : Harmonic) := F.planeValue box K ℓ a b p
  let ξ := labelHarmonic m ι
  have conj (ℓ : Harmonic) : f (-ℓ) = starRingEnd ℂ (f ℓ) := by
    simp only [f, CellMatField.planeValue, labelValueAt, ite_eq_left hz]
    exact closed.2 K ℓ a b p
  have reindex : (∑ ℓ ∈ F.labels K, if ξ = -labelHarmonic m ℓ then starRingEnd ℂ (f ℓ) / 2 else 0) =
      ∑ ℓ ∈ F.labels K, if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0 := by
    refine Finset.sum_nbij' Neg.neg Neg.neg
      (fun ℓ h => (closed.1 K ℓ h).1) (fun ℓ h => (closed.1 K ℓ h).1)
      (fun ℓ _ => neg_neg ℓ) (fun ℓ _ => neg_neg ℓ) ?_
    intro ℓ _
    rw [label_neg, conj ℓ]
  change (∑ ℓ ∈ F.labels K, halfProject ξ (labelHarmonic m ℓ) (f ℓ)) = if ι ∈ F.labels K then f ι else 0
  rw [show (∑ ℓ ∈ F.labels K, halfProject ξ (labelHarmonic m ℓ) (f ℓ)) =
    (∑ ℓ ∈ F.labels K, if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0) +
      ∑ ℓ ∈ F.labels K, if ξ = -labelHarmonic m ℓ then starRingEnd ℂ (f ℓ) / 2 else 0
      from Finset.sum_add_distrib]
  rw [reindex, ← Finset.sum_add_distrib]
  have combine (ℓ : Harmonic) :
      (if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0) +
        (if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0) = if ι = ℓ then f ℓ else 0 := by
    simp only [ξ, (labelHarmonic_injective order).eq_iff]
    split_ifs <;> ring
  simp_rw [combine]
  simp

/-- Shared closed faces have measure zero in the cell integral. -/
theorem ae_containing_single {M : CellMesh} (valid : IsCellMesh M) (K : Fin M.count) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict (M.box K).rect, containing M.box p = {K} := by
  have mem (L : Fin M.count) : MeasurableSet (M.box L).rect := measurableSet_Icc.prod measurableSet_Icc
  have unique : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (M.box K).rect,
      ∀ L : Fin M.count, p ∈ (M.box L).rect → L = K := by
    apply ae_all_iff.mpr
    intro L
    by_cases hLK : L = K
    · exact Filter.Eventually.of_forall fun _ _ => hLK
    · apply ae_iff.mpr
      simp only [hLK, imp_false, not_not]
      change volume.restrict (M.box K).rect (M.box L).rect = 0
      rw [Measure.restrict_apply (mem L)]
      exact valid.boxes_apart L K hLK
  filter_upwards [ae_restrict_mem (mem K), unique] with p hp hu
  have hz : 0 ≤ p.2 := (valid.box_valid K).z_order.1.trans hp.2.1
  ext L
  simp only [containing, Finset.mem_filter, Finset.mem_univ, true_and, abs_of_nonneg hz, Finset.mem_singleton]
  exact ⟨hu L, fun h => h.symm ▸ hp⟩

/-- Almost everywhere the pin coefficient is the stored polynomial of this
cell, with zero for a label omitted by that cell. -/
theorem pinProfile_ae_polynomial {D : CellLayerData k C nE nM} (inst : Instance.IsPinInstance D)
    (order : D.azimuthOrder ≠ 0) (K : Fin D.mesh.count) (i : Fin k) (ι : Harmonic) (a b : Fin 3) :
    (pinProfile D K i ι · a b) =ᵐ[volume.restrict (D.mesh.box K).rect]
      (fun p => if ι ∈ (D.pinValues i).labels K then ((D.pinValues i).comp K ι a b).eval (D.mesh.box K) p else 0) := by
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc : MeasurableSet (D.mesh.box K).rect),
    AssemblyRows.ae_radial_ne_zero (D.mesh.box K), ae_containing_single inst.mesh_valid K] with p hp hr ha
  have valid := inst.mesh_valid.box_valid K
  have hpos : 0 < p.1 := lt_of_le_of_ne (valid.r_order.1.trans hp.1.1) (Ne.symm hr)
  have hz : 0 ≤ p.2 := valid.z_order.1.trans hp.2.1
  simp [pinProfile, cellCoefficient_offAxis _ _ _ (inst.closed i) order _ _ hpos hz,
    ha, CellMatField.planeValue, labelValueAt, hz]

end
end AlpogeBuckmaster.Translation.PinFourier
