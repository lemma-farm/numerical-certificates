import Translation.CreditEnergy
import Translation.CreditPatchGeometry
import Auxiliary.CreditTestForm

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Breakdown.CertCell MeasureTheory Matrix
noncomputable section

/-- The same real test matrix must dominate the patch energy in every direction. -/
def EnergyChecks (P : Bridge.CreditPatch) (A : Tensor (Mat P.testCount P.testCount)) : Prop :=
  ∀ (x : Fin P.testCount → ℝ) (ε : ℝ), 0 < ε →
    0 < ((energyResidual P.testCount P.label.2).eval
      (energyArgs A x P.inner P.outer P.height P.chargeLower P.testSlope ε)).get .here (fun a => Fin.elim0 a)

private def realForm (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, x i * A i j * x j

private theorem realForm_ge (P : Bridge.CreditPatch) (A : Tensor (Mat P.testCount P.testCount))
    (same : decodeTestForm A = P.testForm) (checks : EnergyChecks P A) (x : Fin P.testCount → ℝ) :
    patchEnergyCap P * ∑ i, x i^2 ≤ realForm P.testForm x := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε εpos
  have pass := checks x ε εpos
  rw [energyResidual_eval] at pass
  have formAt (i j : Fin P.testCount) : A (pairCoord i j) = P.testForm i j := congrFun (congrFun same i) j
  simpa only [realForm, patchEnergyCap, formAt] using pass

private theorem realQuad_split (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℂ) :
    Coupling.realQuadForm A x = realForm A (fun i => (x i).re) + realForm A (fun i => (x i).im) := by
  simp only [Coupling.realQuadForm, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum,
    Complex.re_sum, ← mul_assoc, realForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

/-- The finite spectral residual controls both components of a complex test vector. -/
theorem spectral_of_checks (P : Bridge.CreditPatch) (A : Tensor (Mat P.testCount P.testCount))
    (same : decodeTestForm A = P.testForm) (checks : EnergyChecks P A) (c : Fin P.testCount → ℂ) :
    patchEnergyCap P * (∑ i, ‖c i‖^2) ≤ Coupling.realQuadForm P.testForm c := by
  have re := realForm_ge P A same checks (fun i => (c i).re)
  have im := realForm_ge P A same checks (fun i => (c i).im)
  rw [realQuad_split]
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq, Finset.sum_add_distrib, mul_add]
  exact add_le_add re im

/-- Apply the spectral check to the actual physical derivative energy. -/
theorem formBound_of_checks (P : Bridge.CreditPatch) (A : Tensor (Mat P.testCount P.testCount))
    (same : decodeTestForm A = P.testForm) (checks : EnergyChecks P A) (geometry : GeometryFacts P)
    (lip : ∀ i, LipschitzWith P.testSlope (P.test i)) (top : ∀ i r, P.test i (r,P.height) = 0) :
    ∀ c : Fin P.testCount → ℂ,
      ∫ p in Bridge.patch P.inner P.outer P.height,
        Bridge.patchGradSq P.label.2 (P.testCombination c) p / P.charge p * p.1
      ≤ Coupling.realQuadForm P.testForm c := by
  intro c
  exact (energy_le P c geometry.inner_pos geometry.inner_lt_outer.le geometry.height_pos.le geometry.charge_lower_pos
    (fun p => (geometry.charge_between p).1) geometry.charge_measurable lip top).2.trans
    (spectral_of_checks P A same checks c)

end
end AlpogeBuckmaster.Translation.CreditPatch
