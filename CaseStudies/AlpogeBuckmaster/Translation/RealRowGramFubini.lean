import Translation.RealRowGramSpatial
import Translation.RealRowGramPeriod
import Translation.RealRowGramDisjoint

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open FourierReference PinFourier MeasureTheory Set
open Classical
noncomputable section

private def periodCylinderOrder : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × Cylinder :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.prodAssoc.trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)))))

private theorem periodCylinderOrder_eq (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    periodCylinderOrder p = (p.2.1, ((p.1.1, p.2.2), p.1.2)) := rfl

private theorem periodCylinderOrder_preserves_volume : MeasurePreserving periodCylinderOrder := by
  have swapOuter : MeasurePreserving
      (MeasurableEquiv.prodComm : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ)) :=
    Measure.measurePreserving_swap
  have assocOuter : MeasurePreserving
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ ℝ × (ℝ × (ℝ × ℝ))) :=
    volume_preserving_prodAssoc
  have assocInner : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ) :=
    volume_preserving_prodAssoc.symm MeasurableEquiv.prodAssoc
  have swapInner : MeasurePreserving
      (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ) :=
    Measure.measurePreserving_swap
  exact ((MeasurePreserving.id _).prod (((swapInner.prod (MeasurePreserving.id _)).comp
    assocInner))).comp (assocOuter.comp swapOuter)

private abbrev periodInterval : Set ℝ := Icc 0 1
private abbrev angularInterval : Set ℝ := Ioo (-Real.pi) Real.pi

private theorem integral_periodCylinder (K : CellBox) (f : ℝ × Cylinder → ℝ)
    (hc : Continuous f) :
    (∫ σ in periodInterval, ∫ p in cylinderCell K, f (σ, p)) =
      ∫ p in K.rect, ∫ σ in periodInterval, ∫ θ in angularInterval, f (σ, ((p.1, θ), p.2)) := by
  let f' := f ∘ periodCylinderOrder
  have hc' : Continuous f' := by
    apply hc.comp
    change Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => periodCylinderOrder p)
    simp only [periodCylinderOrder_eq]
    fun_prop
  have preimage : periodCylinderOrder ⁻¹' (periodInterval ×ˢ cylinderCell K) =
      K.rect ×ˢ (periodInterval ×ˢ angularInterval) := by
    ext p
    simp only [Set.mem_preimage, periodCylinderOrder_eq, Set.mem_prod, cylinderCell, CellBox.rect]
    tauto
  have h1 : IntegrableOn f (periodInterval ×ˢ cylinderCell K) := by
    apply IntegrableOn.mono_set _ (show periodInterval ×ˢ cylinderCell K ⊆
      periodInterval ×ˢ ((Icc K.r₁ K.r₂ ×ˢ Icc (-Real.pi) Real.pi) ×ˢ Icc K.z₁ K.z₂) from
      prod_mono Subset.rfl (prod_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) Subset.rfl))
    exact hc.continuousOn.integrableOn_compact
      (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc))
  have h2 : IntegrableOn f' (K.rect ×ˢ (periodInterval ×ˢ angularInterval)) := by
    apply IntegrableOn.mono_set _ (show K.rect ×ˢ (periodInterval ×ˢ angularInterval) ⊆
      K.rect ×ˢ (periodInterval ×ˢ Icc (-Real.pi) Real.pi) from
      prod_mono Subset.rfl (prod_mono Subset.rfl Ioo_subset_Icc_self))
    exact hc'.continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc))
  have boxSet : MeasurableSet (periodInterval ×ˢ cylinderCell K) :=
    measurableSet_Icc.prod ((measurableSet_Icc.prod measurableSet_Ioo).prod measurableSet_Icc)
  calc
    _ = ∫ x in periodInterval ×ˢ cylinderCell K, f x := by
      have hf : IntegrableOn f (periodInterval ×ˢ cylinderCell K)
          ((volume : Measure ℝ).prod (volume : Measure Cylinder)) := by
        simpa only [← Measure.volume_eq_prod] using h1
      simpa only [Measure.volume_eq_prod] using (setIntegral_prod f hf).symm
    _ = ∫ x in K.rect ×ˢ (periodInterval ×ˢ angularInterval), f' x := by
      rw [← integral_indicator boxSet,
        ← periodCylinderOrder_preserves_volume.integral_comp' (f := periodCylinderOrder),
        ← preimage, ← integral_indicator (periodCylinderOrder.measurable boxSet)]
      rfl
    _ = ∫ p in K.rect, ∫ t in periodInterval ×ˢ angularInterval, f' (p, t) := by
      have hf : IntegrableOn f' (K.rect ×ˢ (periodInterval ×ˢ angularInterval))
          ((volume : Measure (ℝ × ℝ)).prod (volume : Measure (ℝ × ℝ))) := by
        simpa only [← Measure.volume_eq_prod] using h2
      simpa only [Measure.volume_eq_prod] using setIntegral_prod f' hf
    _ = _ := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      intro p _
      have h3 : IntegrableOn (fun t => f' (p, t)) (periodInterval ×ˢ angularInterval) := by
        apply IntegrableOn.mono_set _ (show periodInterval ×ˢ angularInterval ⊆
          periodInterval ×ˢ Icc (-Real.pi) Real.pi from prod_mono Subset.rfl Ioo_subset_Icc_self)
        exact (hc'.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)
      have hf : IntegrableOn (fun t => f' (p, t)) (periodInterval ×ˢ angularInterval)
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
        simpa only [← Measure.volume_eq_prod] using h3
      simpa only [f', Function.comp_apply, periodCylinderOrder_eq, Measure.volume_eq_prod] using
        setIntegral_prod _ hf

private theorem sample_integrable (K : CellBox) {n rows : ℕ} (R : RowValues n rows)
    (m : ℕ) (a b : Fin rows) (neg : Bool) :
    IntegrableOn (fun σ => ∫ p in cylinderCell K, cylindricalSample R K m a b neg σ p)
      periodInterval := by
  have h : IntegrableOn (fun q : ℝ × Cylinder => cylindricalSample R K m a b neg q.1 q.2)
      (periodInterval ×ˢ cylinderCell K) := by
    apply IntegrableOn.mono_set _ (show periodInterval ×ˢ cylinderCell K ⊆
      periodInterval ×ˢ ((Icc K.r₁ K.r₂ ×ˢ Icc (-Real.pi) Real.pi) ×ˢ Icc K.z₁ K.z₂) from
      prod_mono Subset.rfl (prod_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) Subset.rfl))
    exact (continuous_cylindricalSample R K m a b neg).continuousOn.integrableOn_compact
      (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc))
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h.integral_prod_left

private theorem continuous_wave (ξ : Harmonic) :
    Continuous (fun x : ℝ × ℝ => wave ξ x.1 x.2) := by
  unfold wave
  fun_prop

set_option maxHeartbeats 400000 in
private theorem sample_period (K : CellBox) {n rows : ℕ} (R : RowValues n rows)
    (m : ℕ) (a b : Fin rows) (neg : Bool) :
    (∫ σ in periodInterval, ∫ p in cylinderCell K, cylindricalSample R K m a b neg σ p) =
      ∫ p in K.rect, p.1 * ((2 * Real.pi) * ∑ c : Fin 3,
        torusAverage (labelHarmonic m (signedLabel neg (R.labelOf a)))
          (labelHarmonic m (signedLabel neg (R.labelOf b)))
          (signedTest neg c ((scaledTest R a c).eval K p))
          (signedTest neg c ((scaledTest R b c).eval K p))) := by
  rw [integral_periodCylinder _ _ (continuous_cylindricalSample R K m a b neg)]
  apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
  intro p _
  let f (c : Fin 3) (σ θ : ℝ) :=
    (wave (labelHarmonic m (signedLabel neg (R.labelOf a))) σ θ *
      signedTest neg c ((scaledTest R a c).eval K p)).re *
    (wave (labelHarmonic m (signedLabel neg (R.labelOf b))) σ θ *
      signedTest neg c ((scaledTest R b c).eval K p)).re
  have hf (c : Fin 3) : Continuous (fun x : ℝ × ℝ => f c x.1 x.2) := by
    exact (Complex.continuous_re.comp ((continuous_wave _).mul continuous_const)).mul
      (Complex.continuous_re.comp ((continuous_wave _).mul continuous_const))
  have hfi (c : Fin 3) : IntegrableOn (fun x : ℝ × ℝ => f c x.1 x.2)
      (periodInterval ×ˢ angularInterval) := by
    apply IntegrableOn.mono_set _ (show periodInterval ×ˢ angularInterval ⊆
      periodInterval ×ˢ Icc (-Real.pi) Real.pi from prod_mono Subset.rfl Ioo_subset_Icc_self)
    exact (hf c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have left (c : Fin 3) : IntegrableOn (fun σ => ∫ θ in angularInterval, f c σ θ)
      periodInterval := by
    have h := hfi c
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
    exact h.integral_prod_left
  have right (σ : ℝ) (c : Fin 3) : IntegrableOn (f c σ) angularInterval :=
    ((hf c).comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
      isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have expansion (σ θ : ℝ) :
      cylindricalSample R K m a b neg σ ((p.1, θ), p.2) = p.1 * ∑ c : Fin 3, f c σ θ := by
    rfl
  simp_rw [expansion, integral_const_mul]
  simp_rw [integral_finsetSum _ (fun c _ => right _ c)]
  rw [integral_finsetSum _ (fun c _ => left c)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [torusAverage_eq_symmetric]
  change (∫ σ in periodInterval, ∫ θ in angularInterval, f c σ θ) =
    2 * Real.pi * ((1 / (2 * Real.pi)) * ∫ σ in periodInterval, ∫ θ in angularInterval, f c σ θ)
  field_simp [Real.pi_ne_zero]

private theorem continuous_torusAverage (ξ η : Harmonic) :
    Continuous (fun uv : ℂ × ℂ => torusAverage ξ η uv.1 uv.2) := by
  simp_rw [torusAverage_eq]
  split_ifs <;> fun_prop

private theorem continuous_signedTest_eval (K : CellBox) (P : CellPoly)
    (neg : Bool) (c : Fin 3) :
    Continuous (fun p : ℝ × ℝ => signedTest neg c (P.eval K p)) := by
  have hp : Continuous (P.eval K) := by
    change Continuous (fun p : ℝ × ℝ => P.eval K p)
    simp only [CellPoly.eval, CellBox.refR, CellBox.refZ]
    fun_prop
  unfold signedTest
  exact continuous_const.mul hp

set_option maxHeartbeats 400000 in
private theorem integrable_torusSample (K : CellBox) (P Q : Fin 3 → CellPoly)
    (ξ η : Harmonic) (neg : Bool) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * ((2 * Real.pi) * ∑ c : Fin 3,
      torusAverage ξ η (signedTest neg c ((P c).eval K p))
        (signedTest neg c ((Q c).eval K p)))) K.rect := by
  have hc (c : Fin 3) : Continuous (fun p : ℝ × ℝ =>
      torusAverage ξ η (signedTest neg c ((P c).eval K p))
        (signedTest neg c ((Q c).eval K p))) := by
    change Continuous ((fun uv : ℂ × ℂ => torusAverage ξ η uv.1 uv.2) ∘
      (fun p : ℝ × ℝ => (signedTest neg c ((P c).eval K p),
        signedTest neg c ((Q c).eval K p))))
    exact (continuous_torusAverage ξ η).comp ((continuous_signedTest_eval K (P c) neg c).prodMk
      (continuous_signedTest_eval K (Q c) neg c))
  have hs : IsCompact K.rect := isCompact_Icc.prod isCompact_Icc
  exact (continuous_fst.mul (continuous_const.mul
    (continuous_finsetSum _ (fun c _ => hc c)))).continuousOn.integrableOn_compact hs

private theorem reflectedAverage_sum_eq (m : ℕ) (ι κ : Harmonic)
    (u v : Fin 3 → ℂ) (r : ℝ) :
    r * ((2 * Real.pi) * ∑ c : Fin 3,
      torusAverage (labelHarmonic m (signedLabel false ι)) (labelHarmonic m (signedLabel false κ))
        (signedTest false c (u c)) (signedTest false c (v c))) +
    r * ((2 * Real.pi) * ∑ c : Fin 3,
      torusAverage (labelHarmonic m (signedLabel true ι)) (labelHarmonic m (signedLabel true κ))
        (signedTest true c (u c)) (signedTest true c (v c))) =
      (2 * Real.pi) * (r * ∑ c : Fin 3, reflectedAverage m ι κ c (u c) (v c)) := by
  simp only [reflectedAverage, signedLabel, signedTest, Bool.false_eq_true, ite_false, ite_true,
    one_mul, Finset.sum_add_distrib]
  ring

set_option maxHeartbeats 500000 in
/-- Replay the analytical generator matrix through the finite cell moments. -/
theorem finiteGram_eq_fieldPairingMatrix {M : CellMesh} {rows : ℕ}
    {R : RowValues M.count rows} {m : ℕ} {τ : ℝ}
    (h : Instance.IsRowValues M R m τ) : finiteGram R M.box = R.fieldPairingMatrix M.box m := by
  apply finiteGram_eq_of_cylindrical h
  intro a b
  by_cases same : R.cellOf a = R.cellOf b
  · rw [ite_eq_left same]
    unfold RowValues.fieldPairingMatrix periodPairing
    let K := M.box (R.cellOf a)
    simp_rw [integral_generator_inner_cyl R M.box m a b _ same (h.mesh_valid.box_valid _)]
    rw [integral_add (sample_integrable K R m a b false) (sample_integrable K R m a b true),
      sample_period, sample_period, ← integral_const_mul]
    let fi (neg : Bool) := integrable_torusSample K (scaledTest R a) (scaledTest R b)
      (labelHarmonic m (signedLabel neg (R.labelOf a)))
      (labelHarmonic m (signedLabel neg (R.labelOf b))) neg
    rw [← integral_add (fi false) (fi true)]
    apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
    intro p _
    exact reflectedAverage_sum_eq m (R.labelOf a) (R.labelOf b)
      (fun c => (scaledTest R a c).eval K p) (fun c => (scaledTest R b c).eval K p) p.1
  · rw [ite_eq_right same, fieldPairingMatrix_off_cell h.mesh_valid R m a b same]

end
end AlpogeBuckmaster.Translation.RealRowGram
