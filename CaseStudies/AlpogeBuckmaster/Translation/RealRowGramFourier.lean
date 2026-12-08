import Translation.RealRowGram
import Translation.PinFourierProject

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis MeasureTheory
open FourierReference PinFourier
open private waveFull continuous_wave_term continuous_wave_inner from Translation.PinFourierProject
noncomputable section

def torusAverage (ξ η : Harmonic) (u v : ℂ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ σ in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..(2 * Real.pi),
    (wave ξ σ θ * u).re * (wave η σ θ * v).re

private theorem interval_re {f : ℝ → ℂ} {a b : ℝ} (h : IntervalIntegrable f volume a b) :
    (∫ t in a..b, (f t).re) = (∫ t in a..b, f t).re :=
  Complex.reCLM.intervalIntegral_comp_comm h

theorem torusAverage_eq (ξ η : Harmonic) (u v : ℂ) :
    torusAverage ξ η u v =
      ((if η = ξ then (v * starRingEnd ℂ u) / 2 else 0) +
        (if η = -ξ then (v * u) / 2 else 0)).re := by
  let f (σ θ : ℝ) := wave (η - ξ) σ θ * ((v * starRingEnd ℂ u) / 2)
  let g (σ θ : ℝ) := wave (η + ξ) σ θ * ((v * u) / 2)
  have point (σ θ : ℝ) : (wave ξ σ θ * u).re * (wave η σ θ * v).re =
      (f σ θ + g σ θ).re := by
    simp only [f, g, sub_eq_add_neg, wave_add, wave_neg, Complex.add_re, Complex.mul_re,
      Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
    ring
  have fi (σ : ℝ) : IntervalIntegrable (f σ) volume 0 (2 * Real.pi) :=
    (continuous_wave_term _ _ _).intervalIntegrable ..
  have gi (σ : ℝ) : IntervalIntegrable (g σ) volume 0 (2 * Real.pi) :=
    (continuous_wave_term _ _ _).intervalIntegrable ..
  have fo : IntervalIntegrable (fun σ => ∫ θ in (0 : ℝ)..(2 * Real.pi), f σ θ) volume 0 1 :=
    (continuous_wave_inner _ _).intervalIntegrable ..
  have go : IntervalIntegrable (fun σ => ∫ θ in (0 : ℝ)..(2 * Real.pi), g σ θ) volume 0 1 :=
    (continuous_wave_inner _ _).intervalIntegrable ..
  have inner (σ : ℝ) : (∫ θ in (0 : ℝ)..(2 * Real.pi), (f σ θ + g σ θ).re) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), f σ θ) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi), g σ θ)).re := by
    rw [interval_re ((fi σ).add (gi σ)), intervalIntegral.integral_add (fi σ) (gi σ)]
  unfold torusAverage
  simp_rw [point, inner]
  rw [interval_re (fo.add go), intervalIntegral.integral_add fo go]
  have cast : (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by push_cast; rfl
  rw [← Complex.re_ofReal_mul, ← cast, mul_add]
  simp only [f, g, waveFull, sub_eq_zero, add_eq_zero_iff_eq_neg]

private theorem labelHarmonic_neg (m : ℕ) (ι : ℤ × ℤ) :
    labelHarmonic m (-ι) = -labelHarmonic m ι := by
  apply Prod.ext <;> simp [labelHarmonic, labelTime, labelAzimuth] <;> ring

private theorem labelFlip_neg (ι : ℤ × ℤ) : labelFlip (-ι) = -labelFlip ι := by
  apply Prod.ext <;> simp [labelFlip] <;> ring

private theorem labelFlip_injective : Function.Injective labelFlip := by
  intro ι κ h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [labelFlip] at h₁ h₂
  apply Prod.ext <;> omega

private theorem label_self_neg {ι : ℤ × ℤ} (h : ι = -ι) : ι = 0 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  simp only [Prod.fst_neg, Prod.snd_neg] at h₁ h₂
  apply Prod.ext <;> change _ = (0 : ℤ) <;> omega

private theorem average_label (m : ℕ) (hm : m ≠ 0) (ι κ : ℤ × ℤ)
    (u v : ℂ) :
    torusAverage (labelHarmonic m ι) (labelHarmonic m κ) u v =
      ((if κ = ι then (v * starRingEnd ℂ u) / 2 else 0) +
        (if κ = -ι then (v * u) / 2 else 0)).re := by
  rw [torusAverage_eq, ← labelHarmonic_neg]
  simp only [(labelHarmonic_injective hm).eq_iff]

private theorem flip_average_label (m : ℕ) (hm : m ≠ 0) (ι κ : ℤ × ℤ)
    (a : Fin 3) (u v : ℂ) :
    torusAverage (labelHarmonic m (labelFlip ι)) (labelHarmonic m (labelFlip κ))
      ((frameSign a : ℂ) * u) ((frameSign a : ℂ) * v) =
    torusAverage (labelHarmonic m ι) (labelHarmonic m κ) u v := by
  rw [average_label m hm, average_label m hm, ← labelFlip_neg]
  simp only [labelFlip_injective.eq_iff]
  have sign : (frameSign a : ℂ) * (frameSign a : ℂ) = 1 := by
    by_cases h : a = 0 <;> norm_num [frameSign, h]
  have p₁ : ((frameSign a : ℂ) * v) * starRingEnd ℂ ((frameSign a : ℂ) * u) =
      v * starRingEnd ℂ u := by
    rw [map_mul, Complex.conj_ofReal]
    calc
      _ = ((frameSign a : ℂ) * (frameSign a : ℂ)) * (v * starRingEnd ℂ u) := by ring
      _ = _ := by rw [sign, one_mul]
  have p₂ : ((frameSign a : ℂ) * v) * ((frameSign a : ℂ) * u) = v * u := by
    calc
      _ = ((frameSign a : ℂ) * (frameSign a : ℂ)) * (v * u) := by ring
      _ = _ := by rw [sign, one_mul]
  rw [p₁, p₂]

variable {n rows : ℕ}

def reflectedAverage (m : ℕ) (ι κ : ℤ × ℤ) (a : Fin 3) (u v : ℂ) : ℝ :=
  torusAverage (labelHarmonic m ι) (labelHarmonic m κ) u v +
    torusAverage (labelHarmonic m (labelFlip ι)) (labelHarmonic m (labelFlip κ))
      ((frameSign a : ℂ) * u) ((frameSign a : ℂ) * v)

/-- The Cartesian change of variables for the actual generators. The reflection
uses the flipped harmonics and the two copies of the oriented cell. -/
def CylindricalReduction (R : RowValues n rows) (box : Fin n → CellBox) (m : ℕ) : Prop :=
  ∀ a b, R.fieldPairingMatrix box m a b =
    if R.cellOf a = R.cellOf b then
      (2 * Real.pi) * ∫ p in (box (R.cellOf a)).rect, p.1 *
        ∑ c : Fin 3, reflectedAverage m (R.labelOf a) (R.labelOf b) c
          ((scaledTest R a c).eval (box (R.cellOf a)) p)
          ((scaledTest R b c).eval (box (R.cellOf a)) p)
    else 0

private theorem zero_scaledTest_real {M : CellMesh} {R : RowValues M.count rows} {m : ℕ} {τ : ℝ}
    (h : Instance.IsRowValues M R m τ) (a : Fin rows) (ha : R.labelOf a = 0)
    (c : Fin 3) (p : ℝ × ℝ) :
    starRingEnd ℂ ((scaledTest R a c).eval (M.box (R.cellOf a)) p) =
      (scaledTest R a c).eval (M.box (R.cellOf a)) p := by
  have part : R.realPart a = true := h.zero_label_real a (by simp [ha])
  have real := (h.tests_conj (R.cellOf a) (R.labelOf a) (h.row_tested a)).2 (R.testOf a)
    (h.test_index a) c p
  have hz : -R.labelOf a = R.labelOf a := by simp [ha]
  rw [hz] at real
  have scale_one (P : CellPoly) : P.scale 1 = P := by
    rcases P with ⟨degree, coef⟩
    simp [CellPoly.scale]
  simpa only [scaledTest, part, rowPartFactor, ite_true, scale_one] using real.symm

private theorem reflectedAverage_eq (m : ℕ) (hm : m ≠ 0) (ι κ : Harmonic) (a : Fin 3) (u v : ℂ)
    (hneg : κ = -ι → κ = ι) (hzero : ι = 0 → starRingEnd ℂ u = u) :
    reflectedAverage m ι κ a u v =
      if κ = ι then (if ι = 0 then (2 : ℝ) else 1) * (v * starRingEnd ℂ u).re else 0 := by
  unfold reflectedAverage
  rw [flip_average_label m hm, average_label m hm]
  by_cases eq : κ = ι
  · by_cases zero : ι = 0
    · have neg : κ = -ι := by simp [eq, zero]
      rw [ite_eq_left eq, ite_eq_left neg, ite_eq_left zero, hzero zero]
      simp only [eq, ite_true, Complex.add_re, Complex.div_ofNat_re]
      ring
    · have neg : κ ≠ -ι := fun h => zero (label_self_neg (eq.symm.trans h))
      rw [ite_eq_left eq, ite_eq_right neg, ite_eq_right zero, add_zero, one_mul]
      simp only [eq, ite_true, Complex.div_ofNat_re]
      ring
  · have neg : κ ≠ -ι := fun h => eq (hneg h)
    simp [eq, neg]

theorem pairingReduction_of_cylindrical {M : CellMesh} {R : RowValues M.count rows}
    {m : ℕ} {τ : ℝ} (h : Instance.IsRowValues M R m τ)
    (cyl : CylindricalReduction R M.box m) : PairingReduction R M.box m := by
  intro a b
  rw [cyl a b]
  by_cases cell : R.cellOf a = R.cellOf b
  · rw [ite_eq_left cell]
    have absNeg : R.labelOf b = -R.labelOf a → R.labelOf b = R.labelOf a :=
      h.rows_one_member b a cell.symm
    have avg (c : Fin 3) (p : ℝ × ℝ) :
        reflectedAverage m (R.labelOf a) (R.labelOf b) c
          ((scaledTest R a c).eval (M.box (R.cellOf a)) p)
          ((scaledTest R b c).eval (M.box (R.cellOf a)) p) =
        if R.labelOf b = R.labelOf a then (if R.labelOf a = 0 then (2 : ℝ) else 1) *
          ((scaledTest R b c).eval (M.box (R.cellOf a)) p *
            starRingEnd ℂ ((scaledTest R a c).eval (M.box (R.cellOf a)) p)).re else 0 :=
      reflectedAverage_eq m h.azimuth_pos.ne' _ _ _ _ _ absNeg (fun z => zero_scaledTest_real h a z c p)
    simp_rw [avg]
    by_cases eq : R.labelOf a = R.labelOf b
    · simp only [ite_eq_left eq.symm, ite_eq_left (And.intro cell eq), ← Finset.mul_sum, ← Complex.re_sum]
      by_cases zero : R.labelOf a = 0
      · simp only [harmonicWeight, ite_eq_left zero]
        have pullTwo (x y : ℝ) : x * (2 * y) = 2 * (x * y) := by ring
        simp_rw [pullTwo, integral_const_mul]
        ring
      · simp only [harmonicWeight, ite_eq_right zero, one_mul]
    · simp [cell, eq, Ne.symm eq]
  · simp [cell]

theorem finiteGram_eq_of_cylindrical {M : CellMesh} {R : RowValues M.count rows}
    {m : ℕ} {τ : ℝ} (h : Instance.IsRowValues M R m τ)
    (cyl : CylindricalReduction R M.box m) : finiteGram R M.box = R.fieldPairingMatrix M.box m :=
  finiteGram_eq R M.box m h.mesh_valid.box_valid (pairingReduction_of_cylindrical h cyl)

end
end AlpogeBuckmaster.Translation.RealRowGram
