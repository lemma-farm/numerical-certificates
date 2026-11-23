import Auxiliary.DefectRowsNormalized
import Translation.DefectRowsGeneratorMeasurable
import Translation.RowMixSpectral
import Translation.RealRowGramFubini

namespace AlpogeBuckmaster.Translation.DefectRows
open NumericalCertificates RealNode Matrix MeasureTheory
open Breakdown Breakdown.CertCell
open CreditPatch (decodeTestForm TestFormChecks)
open ShiftEnclosure (vectorTensor)
noncomputable section

variable {D : CellLayerData k C nE nM}

def gramTable (G : Matrix (Fin n) (Fin n) ℝ) : Tensor (Mat n n) := fun o => G (o 0) (o 1)

theorem decodeGramTable (G : Matrix (Fin n) (Fin n) ℝ) :
    decodeTestForm (gramTable G) = G := rfl

def finiteGeneratorGram (D : CellLayerData k C nE nM) :
    Tensor (Mat D.cert.rowCount D.cert.rowCount) :=
  gramTable (RealRowGram.finiteGram D.rows D.mesh.box)

private theorem rowWeight_le_scale {τ : ℝ} (rows : Instance.IsRowInstance D τ)
    (a : Fin D.cert.rowCount) : D.cert.rowWeight a ≤ D.cert.rowBound ^ 2 := by
  rw [rows.rowWeight_eq, RowValues.rowWeightOf]
  exact (div_le_div_of_nonneg_right (rows.values.weight_le _ _ (rows.values.row_tested a))
    rows.coercivity_pos.le).trans rows.rowBound_ge

private theorem mix_norm_sq
    (hG : (D.rows.fieldPairingMatrix D.mesh.box D.azimuthOrder).PosDef) (z : Fin D.cert.rowCount → ℝ) :
    ∑ a, ((D.rows.mix D.mesh.box D.azimuthOrder *ᵥ z) a)^2 =
      z ⬝ᵥ ((D.rows.fieldPairingMatrix D.mesh.box D.azimuthOrder)⁻¹ *ᵥ z) := by
  have hmix : D.rows.mix D.mesh.box D.azimuthOrder =
      hG.isHermitian.cfc (fun x => (Real.sqrt x)⁻¹) := by
    unfold RowValues.mix
    rw [dite_eq_left hG.isHermitian]
  rw [hmix]
  simpa only [dotProduct, pow_two] using RowMixSpectral.inverseSqrt_quad hG z

/-- Bound the paper's normalized rows using raw generator pairings. Spectral
normalization contributes the inverse Gram, so no inverse-square-root table is required. -/
theorem rows_le_of_generator_checks {τ b : ℝ} (rows : Instance.IsRowInstance D τ)
    {gram inverse : Tensor (Mat D.cert.rowCount D.cert.rowCount)}
    (gram_eq : decodeTestForm gram = D.rows.fieldPairingMatrix D.mesh.box D.azimuthOrder)
    (gramChecks : TestFormChecks gram inverse)
    {F : ℝ → Space → Space} {cap : Fin D.cert.rowCount → ℝ}
    (pairs : GeneratorChecks (D := D) F cap degree)
    (budget : NormalizedBudgetChecks inverse cap D.cert.rowBound b) :
    D.cert.rows F ≤ b := by
  have hG := CreditPatch.testForm_posDef gramChecks
  rw [gram_eq] at hG
  have hInv := CreditPatch.inverse_eq gramChecks
  rw [gram_eq] at hInv
  obtain ⟨hb, hcost⟩ := budget.sound
  let z := generatorPairings D F
  apply Real.sqrt_le_iff.mpr ⟨hb, ?_⟩
  calc
    ∑ a, D.cert.rowWeight a * periodPairing F (D.cert.rowField a)^2
      = ∑ a, D.cert.rowWeight a * ((D.rows.mix D.mesh.box D.azimuthOrder *ᵥ z) a)^2 := by
          apply Finset.sum_congr rfl
          intro a _
          rw [normalized_pairings_eq rows pairs]
    _ ≤ ∑ a, D.cert.rowBound^2 * ((D.rows.mix D.mesh.box D.azimuthOrder *ᵥ z) a)^2 :=
      Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (rowWeight_le_scale rows a) (sq_nonneg _))
    _ = D.cert.rowBound^2 * (z ⬝ᵥ (decodeTestForm inverse *ᵥ z)) := by
      rw [← Finset.mul_sum, hInv, mix_norm_sq hG]
    _ ≤ D.cert.rowBound^2 * generatorCharge (decodeTestForm inverse) cap :=
      mul_le_mul_of_nonneg_left (quadratic_le_generatorCharge _ (generatorPairings_le pairs)) (sq_nonneg _)
    _ ≤ b^2 := hcost

/-- The same generator checks can use a finite evaluator agreeing almost
everywhere with the actual defect on every time slice. -/
theorem defect_rows_of_normalized_checks {τ : ℝ} (rows : Instance.IsRowInstance D τ)
    {inverse : Tensor (Mat D.cert.rowCount D.cert.rowCount)}
    (gramChecks : TestFormChecks (finiteGeneratorGram D) inverse)
    (defect : (Fin k → ℝ) → ℝ → Space → Space)
    (same : ∀ q ∈ D.cert.params, ∀ σ ∈ Set.Icc (0 : ℝ) 1, D.cert.defect q σ =ᵐ[volume] defect q σ)
    (cap : (Fin k → ℝ) → Fin D.cert.rowCount → ℝ)
    (pairs : ∀ q ∈ D.cert.params, GeneratorChecks (D := D) (defect q) (cap q) degree)
    (budget : ∀ q ∈ D.cert.params,
      NormalizedBudgetChecks inverse (cap q) D.cert.rowBound (D.cert.defectRowBound q)) :
    ∀ q ∈ D.cert.params, D.cert.rows (D.cert.defect q) ≤ D.cert.defectRowBound q := by
  intro q hq
  rw [rows_congr_ae D.cert (D.cert.defect q) (defect q) (same q hq)]
  have matchGram : decodeTestForm (finiteGeneratorGram D) =
      D.rows.fieldPairingMatrix D.mesh.box D.azimuthOrder := by
    rw [finiteGeneratorGram, decodeGramTable]
    exact RealRowGram.finiteGram_eq_fieldPairingMatrix rows.values
  exact rows_le_of_generator_checks rows matchGram gramChecks (pairs q hq) (budget q hq)

/-- The inverse candidate and generator caps are shared by all the tests for
one evaluated defect field and all admissible parameter values. -/
structure NormalizedChecks (D : CellLayerData k C nE nM)
    (defect : (Fin k → ℝ) → ℝ → Space → Space) (degree : ℕ) where
  inverse : Tensor (Mat D.cert.rowCount D.cert.rowCount)
  gram : TestFormChecks (finiteGeneratorGram D) inverse
  cap : Fin D.cert.rowCount → ℝ
  coefficients : Fin D.cert.rowCount → Tensor (CellIntegral.Coeff degree)
  error : Fin D.cert.rowCount → ℝ
  pairingPoint : ∀ q ∈ D.cert.params, ∀ a, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    ∀ y ∈ Metric.closedBall (0 : Space) (meshRadius D.mesh), ∀ ε > 0,
      0 < OffsetEnclosure.pairingAt (coefficients a) t (vectorTensor (defect q t y))
        (vectorTensor (D.rows.generatorField D.mesh.box D.azimuthOrder a t y)) (error a) ε
  pairingCost : ∀ a, ∀ ε > 0,
    0 < OffsetEnclosure.pairingCost (coefficients a) (meshRadius D.mesh) 0 (error a) (cap a) ε
  budget : ∀ q ∈ D.cert.params,
    NormalizedBudgetChecks inverse cap D.cert.rowBound (D.cert.defectRowBound q)

theorem NormalizedChecks.sound {τ : ℝ} {defect : (Fin k → ℝ) → ℝ → Space → Space}
    (checks : NormalizedChecks D defect degree) (rows : Instance.IsRowInstance D τ)
    (meas : ∀ q ∈ D.cert.params, Measurable fun p : ℝ × Space => defect q p.1 p.2)
    (same : ∀ q ∈ D.cert.params, ∀ σ ∈ Set.Icc (0 : ℝ) 1, D.cert.defect q σ =ᵐ[volume] defect q σ) :
    ∀ q ∈ D.cert.params, D.cert.rows (D.cert.defect q) ≤ D.cert.defectRowBound q :=
  defect_rows_of_normalized_checks rows checks.gram
    defect same (fun _ => checks.cap) (fun q hq a =>
      generatorPairingChecks_of_measurable D (meas q hq) a (checks.coefficients a)
        (checks.error a) (checks.cap a) (checks.pairingPoint q hq a) (checks.pairingCost a))
    checks.budget

end
end AlpogeBuckmaster.Translation.DefectRows
