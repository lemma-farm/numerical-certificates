import Translation.RealRowGramFrames
import Translation.RealRowGramCylinderMeasure

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open FourierReference PinFourier MeasureTheory Set
open Classical
noncomputable section

variable {n rows : ℕ}

abbrev Cylinder := (ℝ × ℝ) × ℝ

def cylinderCell (K : CellBox) : Set Cylinder :=
  (Icc K.r₁ K.r₂ ×ˢ Ioo (-Real.pi) Real.pi) ×ˢ Icc K.z₁ K.z₂

private def negativeCylinder (K : CellBox) : Set Cylinder :=
  (Icc K.r₁ K.r₂ ×ˢ Ioo (-Real.pi) Real.pi) ×ˢ Icc (-K.z₂) (-K.z₁)

private theorem measurableSet_cylinderCell (K : CellBox) :
    MeasurableSet (cylinderCell K) :=
  (measurableSet_Icc.prod measurableSet_Ioo).prod measurableSet_Icc

private theorem measurableSet_negativeCylinder (K : CellBox) :
    MeasurableSet (negativeCylinder K) :=
  (measurableSet_Icc.prod measurableSet_Ioo).prod measurableSet_Icc

def signedLabel (neg : Bool) (ι : Harmonic) : Harmonic :=
  if neg then labelFlip ι else ι

def signedTest (neg : Bool) (c : Fin 3) (u : ℂ) : ℂ :=
  (if neg then (frameSign c : ℂ) else 1) * u

def cylindricalSample (R : RowValues n rows) (K : CellBox)
    (m : ℕ) (a b : Fin rows) (neg : Bool) (σ : ℝ) (p : Cylinder) : ℝ :=
  p.1.1 * ∑ c : Fin 3,
    (labelPhase m (signedLabel neg (R.labelOf a)) σ p.1.2 *
      signedTest neg c ((scaledTest R a c).eval K (p.1.1, p.2))).re *
    (labelPhase m (signedLabel neg (R.labelOf b)) σ p.1.2 *
      signedTest neg c ((scaledTest R b c).eval K (p.1.1, p.2))).re

theorem continuous_cylindricalSample (R : RowValues n rows) (K : CellBox)
    (m : ℕ) (a b : Fin rows) (neg : Bool) :
    Continuous (fun p : ℝ × Cylinder => cylindricalSample R K m a b neg p.1 p.2) := by
  unfold cylindricalSample labelPhase signedTest
  fun_prop [CellPoly.eval, CellBox.refR, CellBox.refZ]

private def flipHeight : Cylinder ≃ᵐ Cylinder :=
  (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg ℝ)

private theorem flipHeight_eq (p : Cylinder) : flipHeight p = (p.1, -p.2) := rfl

private theorem flipHeight_preserves_volume : MeasurePreserving flipHeight := by
  rw [Measure.volume_eq_prod]
  exact MeasurePreserving.prod (MeasurePreserving.id _)
    (Measure.measurePreserving_neg (volume : Measure ℝ))

private theorem preimage_flipHeight (K : CellBox) :
    flipHeight ⁻¹' cylinderCell K = negativeCylinder K := by
  ext p
  simp only [cylinderCell, negativeCylinder, Set.mem_preimage, flipHeight_eq, Set.mem_prod, Set.mem_Icc, neg_le, le_neg]
  tauto

private theorem height_ne_zero_ae : ∀ᵐ p : Cylinder ∂volume, p.2 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun measurable_snd measurable_const).compl).2
  apply Filter.Eventually.of_forall
  intro _
  rw [ae_iff]
  simp

set_option maxHeartbeats 400000 in
/-- The spatial generator pairing splits into two finite-cylinder integrals. -/
theorem integral_generator_inner_cyl (R : RowValues n rows) (box : Fin n → CellBox)
    (m : ℕ) (a b : Fin rows) (σ : ℝ) (same : R.cellOf a = R.cellOf b)
    (hk : IsCellBox (box (R.cellOf a))) :
    (∫ y, inner ℝ (R.generatorField box m a σ y) (R.generatorField box m b σ y)) =
      (∫ p in cylinderCell (box (R.cellOf a)), cylindricalSample R (box (R.cellOf a)) m a b false σ p) +
      (∫ p in cylinderCell (box (R.cellOf a)), cylindricalSample R (box (R.cellOf a)) m a b true σ p) := by
  let K := box (R.cellOf a)
  let g := cylindricalSample R K m a b false σ
  let h := cylindricalSample R K m a b true σ
  have plus : IntegrableOn g (cylinderCell K) := by
    apply IntegrableOn.mono_set _ (show cylinderCell K ⊆
      (Icc K.r₁ K.r₂ ×ˢ Icc (-Real.pi) Real.pi) ×ˢ Icc K.z₁ K.z₂ from
      prod_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) Subset.rfl)
    exact ((continuous_cylindricalSample R K m a b false).comp
      (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
  have minus : IntegrableOn (h ∘ flipHeight) (negativeCylinder K) := by
    apply IntegrableOn.mono_set _ (show negativeCylinder K ⊆
      (Icc K.r₁ K.r₂ ×ˢ Icc (-Real.pi) Real.pi) ×ˢ Icc (-K.z₂) (-K.z₁) from
      prod_mono (prod_mono Subset.rfl Ioo_subset_Icc_self) Subset.rfl)
    refine (((continuous_cylindricalSample R K m a b true).comp
      (continuous_const.prodMk continuous_id)).comp ?_).continuousOn.integrableOn_compact
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    change Continuous (fun p : Cylinder => flipHeight p)
    simp only [flipHeight_eq]
    fun_prop
  have target : MeasurableSet (polarCoord.target ×ˢ (univ : Set ℝ)) :=
    polarCoord.open_target.measurableSet.prod MeasurableSet.univ
  rw [integral_cylinder, ← integral_indicator target]
  have changeHeight :
      (∫ p in cylinderCell K, h p) = ∫ p in negativeCylinder K, (h ∘ flipHeight) p := by
    rw [← integral_indicator (measurableSet_cylinderCell K),
      ← flipHeight_preserves_volume.integral_comp' (f := flipHeight)]
    rw [← integral_indicator (measurableSet_negativeCylinder K), ← preimage_flipHeight]
    rfl
  rw [show (∫ p in cylinderCell K, cylindricalSample R K m a b true σ p) = _ from changeHeight,
    ← integral_indicator (measurableSet_cylinderCell K),
    ← integral_indicator (measurableSet_negativeCylinder K),
    ← integral_add (plus.integrable_indicator (measurableSet_cylinderCell K))
      (minus.integrable_indicator (measurableSet_negativeCylinder K))]
  apply integral_congr_ae
  filter_upwards [height_ne_zero_ae] with p hp
  rcases p with ⟨⟨r, θ⟩, z⟩
  have r₀ : 0 ≤ K.r₁ := hk.r_order.1
  have z₀ : 0 ≤ K.z₁ := hk.z_order.1
  have polar : polarCoord.target = Set.Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  change z ≠ 0 at hp
  change (polarCoord.target ×ˢ (univ : Set ℝ)).indicator _ ((r, θ), z) =
    (cylinderCell K).indicator g ((r, θ), z) +
      (negativeCylinder K).indicator (h ∘ flipHeight) ((r, θ), z)
  by_cases angle : θ ∈ Ioo (-Real.pi) Real.pi
  · by_cases hr : 0 < r
    · have mempolar : ((r,θ),z) ∈ polarCoord.target ×ˢ (univ : Set ℝ) := by
        rw [polar]
        exact ⟨⟨hr, angle⟩, mem_univ _⟩
      rw [indicator_of_mem mempolar, generatorField_inner_cyl R box m a b σ r θ z hr same]
      rcases lt_or_gt_of_ne hp with hz | hz
      · have hn : ¬ 0 ≤ z := hz.not_ge
        have nz : ¬ K.z₁ ≤ z := (hz.trans_le z₀).not_ge
        have np : ((r,θ),z) ∉ cylinderCell K := fun hmem => nz hmem.2.1
        have nm : ((r,θ),z) ∈ negativeCylinder K ↔ (r, |z|) ∈ K.rect := by
          simp only [negativeCylinder, CellBox.rect, mem_prod, mem_Icc, angle, and_true,
            abs_of_neg hz, neg_le, le_neg]
          tauto
        rw [indicator_of_notMem np, zero_add, indicator_apply, nm, mul_ite, mul_zero]
        split_ifs
        · simp [h, cylindricalSample, signedLabel, signedTest, flipHeight_eq, activeLabel,
            reflectedTest, generatorComponent, hn, abs_of_neg hz, same, K]
        · rfl
      · have pz : ¬ z ≤ -K.z₁ := ((neg_nonpos.mpr z₀).trans_lt hz).not_ge
        have nn : ((r,θ),z) ∉ negativeCylinder K := fun hmem => pz hmem.2.2
        have pm : ((r,θ),z) ∈ cylinderCell K ↔ (r, |z|) ∈ K.rect := by
          simp only [cylinderCell, CellBox.rect, mem_prod, angle, and_true, abs_of_pos hz]
        rw [indicator_of_notMem nn, add_zero, indicator_apply, pm, mul_ite, mul_zero]
        split_ifs
        · simp [g, cylindricalSample, signedLabel, signedTest, activeLabel, reflectedTest,
            generatorComponent, hz.le, abs_of_pos hz, same, K]
        · rfl
    · rcases (le_of_not_gt hr).lt_or_eq with hr | hr
      · have rr : ¬ K.r₁ ≤ r := (hr.trans_le r₀).not_ge
        have np : ((r,θ),z) ∉ cylinderCell K := fun hmem => rr hmem.1.1.1
        have nn : ((r,θ),z) ∉ negativeCylinder K := fun hmem => rr hmem.1.1.1
        simp [indicator_of_notMem np, indicator_of_notMem nn, hr.not_gt]
      · subst r
        simp [g, h, cylindricalSample, flipHeight_eq, Function.comp_apply, Set.indicator_apply]
  · have np : ((r,θ),z) ∉ cylinderCell K := fun hmem => angle hmem.1.2
    have nn : ((r,θ),z) ∉ negativeCylinder K := fun hmem => angle hmem.1.2
    simp [indicator_of_notMem np, indicator_of_notMem nn, angle]

end
end AlpogeBuckmaster.Translation.RealRowGram
