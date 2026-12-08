import Auxiliary.CreditEnergy
import PaperDefinitions
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace AlpogeBuckmaster.Translation.CreditPatch
open Breakdown.CertCell.Bridge MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

private def combinationSlope (P : CreditPatch) (c : Fin P.testCount → ℂ) : ℝ≥0 :=
  P.testSlope * ∑ i, ‖c i‖₊

private theorem combination_lipschitz (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (lip : ∀ i, LipschitzWith P.testSlope (P.test i)) :
    LipschitzWith (combinationSlope P c) (P.testCombination c) := by
  apply LipschitzWith.of_dist_le_mul
  intro p q
  rw [dist_eq_norm, CreditPatch.testCombination, CreditPatch.testCombination, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖(starRingEnd ℂ) (c i) * (P.test i p : ℂ) -
        (starRingEnd ℂ) (c i) * (P.test i q : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ i, ‖c i‖ * (P.testSlope * dist p q) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using (lip i).dist_le_mul p q) (norm_nonneg _)
    _ = (combinationSlope P c : ℝ) * dist p q := by
      rw [← Finset.sum_mul]
      simp only [combinationSlope, NNReal.coe_mul, NNReal.coe_sum, coe_nnNorm]
      ring

private theorem combinationSlope_sq_le (P : CreditPatch) (c : Fin P.testCount → ℂ) :
    (combinationSlope P c : ℝ)^2 ≤ (P.testCount : ℝ) * (P.testSlope : ℝ)^2 * ∑ i, ‖c i‖^2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin P.testCount))) (f := fun i => ‖c i‖)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  simp only [combinationSlope, NNReal.coe_mul, NNReal.coe_sum, coe_nnNorm, mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (P.testSlope : ℝ))]

private theorem combination_value_le (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (lip : LipschitzWith (combinationSlope P c) (P.testCombination c))
    (top : ∀ i r, P.test i (r,P.height) = 0) (p : ℝ × ℝ)
    (z₀ : 0 ≤ p.2) (z₁ : p.2 ≤ P.height) :
    ‖P.testCombination c p‖ ≤ (combinationSlope P c : ℝ) * P.height := by
  have htop : P.testCombination c (p.1,P.height) = 0 := by simp [CreditPatch.testCombination, top]
  have hdist : dist p (p.1,P.height) ≤ P.height := by
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr z₁)]
    exact max_le (z₀.trans z₁) (by linarith)
  simpa only [htop, dist_zero_right] using lip.dist_le_mul_of_le hdist

private theorem combination_deriv_le (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (lip : LipschitzWith (combinationSlope P c) (P.testCombination c)) (p v : ℝ × ℝ)
    (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ (P.testCombination c) p v‖ ≤ (combinationSlope P c : ℝ) := by
  have fbound : ‖fderiv ℝ (P.testCombination c) p‖ ≤ (combinationSlope P c : ℝ) :=
    norm_fderiv_le_of_lipschitz ℝ lip
  calc
    _ ≤ ‖fderiv ℝ (P.testCombination c) p‖ * ‖v‖ := (fderiv ℝ (P.testCombination c) p).le_opNorm v
    _ ≤ (combinationSlope P c : ℝ) * 1 :=
      mul_le_mul fbound hv (norm_nonneg _) (combinationSlope P c).coe_nonneg
    _ = _ := mul_one _

def patchEnergyCap (P : CreditPatch) : ℝ :=
  energyCap P.testCount P.inner P.outer P.height P.chargeLower P.testSlope P.label.2

private def energyDensity (P : CreditPatch) (c : Fin P.testCount → ℂ) (p : ℝ × ℝ) : ℝ :=
  patchGradSq P.label.2 (P.testCombination c) p / P.charge p * p.1

private theorem density_nonneg (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (inner : 0 < P.inner) (lower : 0 < P.chargeLower)
    (charge : ∀ p, P.chargeLower ≤ P.charge p) (p : ℝ × ℝ) (hp : p ∈ P.region) :
    0 ≤ energyDensity P c p := by
  have hpR : 0 ≤ p.1 := inner.le.trans hp.1.1
  have hpCharge : 0 ≤ P.charge p := lower.le.trans (charge p)
  unfold energyDensity patchGradSq
  positivity

private theorem density_le (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (inner : 0 < P.inner) (lower : 0 < P.chargeLower)
    (charge : ∀ p, P.chargeLower ≤ P.charge p)
    (lip : ∀ i, LipschitzWith P.testSlope (P.test i))
    (top : ∀ i r, P.test i (r,P.height) = 0) (p : ℝ × ℝ) (hp : p ∈ P.region) :
    energyDensity P c p ≤ densityCap P.testCount P.inner P.outer P.height P.chargeLower
      P.testSlope P.label.2 * ∑ i, ‖c i‖^2 := by
  let L := (combinationSlope P c : ℝ)
  let Q : ℝ := ∑ i, ‖c i‖^2
  let k : ℝ := P.label.2
  let phi := P.testCombination c
  let G := patchGradSq P.label.2 phi p
  have hpR : 0 < p.1 := inner.trans_le hp.1.1
  have hout : 0 ≤ P.outer := hpR.le.trans hp.1.2
  have hL : 0 ≤ L := (combinationSlope P c).coe_nonneg
  have hG : 0 ≤ G := by unfold G patchGradSq; positivity
  have hc := combination_lipschitz P c lip
  have dr := combination_deriv_le P c hc p (1,0) (by simp [Prod.norm_def])
  have dz := combination_deriv_le P c hc p (0,1) (by simp [Prod.norm_def])
  have phiBound := combination_value_le P c hc top p hp.2.1 hp.2.2
  have potential : ‖phi p‖^2 / p.1^2 ≤ (L * P.height)^2 / P.inner^2 := by
    calc
      _ ≤ (L * P.height)^2 / p.1^2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) phiBound 2) (sq_nonneg _)
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos inner)
        (pow_le_pow_left₀ inner.le hp.1.1 2)
  let angular := 2 + k^2 * P.height^2 / P.inner^2
  have hAngular : 0 ≤ angular := by unfold angular; positivity
  have grad : G ≤ L^2 * angular := by
    calc
      _ ≤ L^2 + L^2 + k^2 * ((L * P.height)^2 / P.inner^2) := by
        unfold G patchGradSq
        change ‖fderiv ℝ phi p (1,0)‖^2 + ‖fderiv ℝ phi p (0,1)‖^2 +
          k^2 * ‖phi p‖^2 / p.1^2 ≤ _
        rw [mul_div_assoc]
        exact add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) dr 2)
          (pow_le_pow_left₀ (norm_nonneg _) dz 2)) (mul_le_mul_of_nonneg_left potential (sq_nonneg _))
      _ = _ := by unfold angular; ring
  have grad' : G ≤ (P.testCount : ℝ) * (P.testSlope : ℝ)^2 * Q * angular :=
    grad.trans (mul_le_mul_of_nonneg_right (combinationSlope_sq_le P c) hAngular)
  calc
    energyDensity P c p = G / P.charge p * p.1 := rfl
    _ ≤ G / P.chargeLower * p.1 := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hG lower (charge p)) hpR.le
    _ ≤ G / P.chargeLower * P.outer := mul_le_mul_of_nonneg_left hp.1.2 (div_nonneg hG lower.le)
    _ ≤ ((P.testCount : ℝ) * (P.testSlope : ℝ)^2 * Q * angular) / P.chargeLower * P.outer :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right grad' lower.le) hout
    _ = _ := by unfold densityCap angular k Q; ring

private theorem density_measurable (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (charge : Measurable P.charge) (lip : ∀ i, LipschitzWith P.testSlope (P.test i)) :
    Measurable (energyDensity P c) := by
  have dr := measurable_fderiv_apply_const ℝ (P.testCombination c) (1,0)
  have dz := measurable_fderiv_apply_const ℝ (P.testCombination c) (0,1)
  have value := (combination_lipschitz P c lip).continuous.measurable
  unfold energyDensity patchGradSq
  exact (((dr.norm.pow_const 2).add (dz.norm.pow_const 2)).add
    ((measurable_const.mul (value.norm.pow_const 2)).div (measurable_fst.pow_const 2))).div charge |>.mul measurable_fst

/-- The actual derivative energy is integrable and enclosed by the physical
patch area times the uniform bound, including points where the derivative is zero. -/
theorem energy_le (P : CreditPatch) (c : Fin P.testCount → ℂ)
    (inner : 0 < P.inner) (width : P.inner ≤ P.outer) (height : 0 ≤ P.height)
    (lower : 0 < P.chargeLower) (charge : ∀ p, P.chargeLower ≤ P.charge p)
    (chargeMeasurable : Measurable P.charge) (lip : ∀ i, LipschitzWith P.testSlope (P.test i))
    (top : ∀ i r, P.test i (r,P.height) = 0) :
    IntegrableOn (energyDensity P c) P.region ∧
    (∫ p in patch P.inner P.outer P.height, patchGradSq P.label.2 (P.testCombination c) p / P.charge p * p.1) ≤
      patchEnergyCap P * ∑ i, ‖c i‖^2 := by
  let cap := densityCap P.testCount P.inner P.outer P.height P.chargeLower P.testSlope P.label.2 * ∑ i, ‖c i‖^2
  have compact : IsCompact P.region := isCompact_Icc.prod isCompact_Icc
  have constant : IntegrableOn (fun _ : ℝ × ℝ => cap) P.region := integrableOn_const compact.measure_lt_top.ne
  have aeCap : ∀ᵐ p ∂(volume.restrict P.region), energyDensity P c p ≤ cap := by
    filter_upwards [ae_restrict_mem compact.measurableSet] with p hp
    exact density_le P c inner lower charge lip top p hp
  have int : IntegrableOn (energyDensity P c) P.region := by
    apply constant.mono' (density_measurable P c chargeMeasurable lip).aestronglyMeasurable
    filter_upwards [ae_restrict_mem compact.measurableSet, aeCap] with p hp h
    rwa [Real.norm_eq_abs, abs_of_nonneg (density_nonneg P c inner lower charge p hp)]
  refine ⟨int, ?_⟩
  change (∫ p in P.region, energyDensity P c p) ≤ _
  apply (integral_mono_ae int constant aeCap).trans_eq
  rw [integral_const, measureReal_restrict_apply_univ, CreditPatch.region, patch,
    Measure.volume_eq_prod, measureReal_prod_prod]
  simp [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal, sub_nonneg.mpr width, height,
    smul_eq_mul, cap, patchEnergyCap, energyCap, mul_assoc]

end
end AlpogeBuckmaster.Translation.CreditPatch
