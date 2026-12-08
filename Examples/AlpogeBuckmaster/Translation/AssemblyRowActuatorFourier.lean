import Translation.PinFourier

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Breakdown.CoerciveWeak FourierReference PinFourier
open Breakdown.CellCert.CellAnalysis (CellBox cylPoint)
open Classical
open private rotationCLM_apply rotation_frame from Translation.PinFourierGeometry
open private frame_zero from Translation.PinFourier
open private sum_coord from Translation.DefectFieldsCoordinates
noncomputable section

private theorem vecSamples_offAxis (F : CellVecField count) (box : Fin count → CellBox) (m : ℕ)
    (p : ℝ × ℝ) (hr : 0 < p.1) (c : Fin 3) (τ φ : ℝ) :
    axialRot (-φ) (F.field box m τ (axialRot φ (planePoint p))) c =
      ∑ e ∈ (containing box p).sigma F.labels,
        (wave (labelHarmonic m e.2) τ φ * F.planeValue box e.1 e.2 c p).re := by
  rw [axialRot_planePoint, CellVecField.field, rotation_sum, sum_coord, Finset.sum_sigma,
    containing, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro K _
  by_cases h : (p.1, |p.2|) ∈ (box K).rect
  · rw [ite_eq_left h, Set.indicator_of_mem ((mem_solid_cyl (box K) p φ hr.le).2 h),
      pointPlane_cyl p φ hr.le]
    simp_rw [phase_angle m _ _ _ _ _ hr]
    rw [← rotationCLM_apply]
    simp only [map_sum, map_smul, sum_coord, rotationCLM_apply, rotation_frame,
      angle_frame_sub _ _ _ hr, PiLp.smul_apply, smul_eq_mul, frame_zero, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, wave, labelPhase, labelHarmonic]
  · rw [ite_eq_right h, Set.indicator_of_notMem (fun hy => h ((mem_solid_cyl (box K) p φ hr.le).1 hy))]
    simp [← rotationCLM_apply]

private theorem label_neg (m : ℕ) (ι : Harmonic) : labelHarmonic m (-ι) = -labelHarmonic m ι := by
  apply Prod.ext
  · simp [labelHarmonic, labelTime]
    ring
  · simp [labelHarmonic, labelAzimuth]

theorem cellVecField_labelVel_offAxis (F : CellVecField count) (box : Fin count → CellBox) (m : ℕ)
    (closed : F.IsConjugateClosed box) (order : m ≠ 0) (ι : Harmonic) (p : ℝ × ℝ)
    (hr : 0 < p.1) (hz : 0 ≤ p.2) (c : Fin 3) :
    labelVel m ι (F.field box m) p c =
      ∑ K ∈ containing box p, if ι ∈ F.labels K then (F.comp K ι c).eval (box K) p else 0 := by
  change modeAverage (labelHarmonic m ι)
    (fun τ φ (_ : Unit) => axialRot (-φ) (F.field box m (0 + τ) (axialRot φ (planePoint p))) c) () = _
  simp only [zero_add]
  rw [projectsWaves (Entry count) Unit ((containing box p).sigma F.labels)
    (fun e => labelHarmonic m e.2) (fun e => F.planeValue box e.1 e.2 c p) _ ()
    (vecSamples_offAxis F box m p hr c), Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro K _
  let f (ℓ : Harmonic) := F.planeValue box K ℓ c p
  let ξ := labelHarmonic m ι
  have conj (ℓ : Harmonic) : f (-ℓ) = starRingEnd ℂ (f ℓ) := by
    simp only [f, CellVecField.planeValue, labelValueAt, ite_eq_left hz]
    exact closed.2 K ℓ c p
  have reindex :
      (∑ ℓ ∈ F.labels K, if ξ = -labelHarmonic m ℓ then starRingEnd ℂ (f ℓ) / 2 else 0) =
        ∑ ℓ ∈ F.labels K, if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0 := by
    refine Finset.sum_nbij' Neg.neg Neg.neg
      (fun ℓ h => (closed.1 K ℓ h).1) (fun ℓ h => (closed.1 K ℓ h).1)
      (fun ℓ _ => neg_neg ℓ) (fun ℓ _ => neg_neg ℓ) ?_
    intro ℓ _
    rw [label_neg, conj ℓ]
  change (∑ ℓ ∈ F.labels K, halfProject ξ (labelHarmonic m ℓ) (f ℓ)) =
    if ι ∈ F.labels K then (F.comp K ι c).eval (box K) p else 0
  rw [show (∑ ℓ ∈ F.labels K, halfProject ξ (labelHarmonic m ℓ) (f ℓ)) =
    (∑ ℓ ∈ F.labels K, if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0) +
      ∑ ℓ ∈ F.labels K, if ξ = -labelHarmonic m ℓ then starRingEnd ℂ (f ℓ) / 2 else 0
      from Finset.sum_add_distrib, reindex, ← Finset.sum_add_distrib]
  have combine (ℓ : Harmonic) :
      (if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0) +
        (if ξ = labelHarmonic m ℓ then f ℓ / 2 else 0) = if ι = ℓ then f ℓ else 0 := by
    simp only [ξ, (labelHarmonic_injective order).eq_iff]
    split_ifs <;> ring
  simp_rw [combine]
  simp [f, CellVecField.planeValue, labelValueAt, hz]

end
end AlpogeBuckmaster.Translation.AssemblyRows
