import Translation.DefectRows

namespace AlpogeBuckmaster.Translation.DefectRows

open NumericalCertificates Breakdown Breakdown.CertCell MeasureTheory
noncomputable section

private theorem periodPairing_congr_ae (F G M : ℝ → Space → Space)
    (same : ∀ σ ∈ Set.Icc (0 : ℝ) 1, F σ =ᵐ[volume] G σ) :
    periodPairing F M = periodPairing G M := by
  unfold periodPairing
  apply setIntegral_congr_fun measurableSet_Icc
  intro σ hσ
  apply integral_congr_ae
  filter_upwards [same σ hσ] with y hy
  rw [hy]

/-- Spatial almost-everywhere agreement preserves the normalized row measurement. -/
theorem rows_congr_ae (d : ExtendedCertificateData k) (F G : ℝ → Space → Space)
    (same : ∀ σ ∈ Set.Icc (0 : ℝ) 1, F σ =ᵐ[volume] G σ) :
    d.rows F = d.rows G := by
  unfold ExtendedCertificateData.rows rowNorm
  simp_rw [periodPairing_congr_ae F G _ same]

/-- The row pairing checks may use a finite derivative evaluator that
agrees with the defect outside a spatial null set on each time slice. -/
theorem defect_rows_of_evaluated_pairings {D : CellLayerData k C nE nM} {τ : ℝ}
    (rows : Instance.IsRowInstance D τ)
    (defect : (Fin k → ℝ) → ℝ → Space → Space)
    (same : ∀ q ∈ D.cert.params, ∀ σ ∈ Set.Icc (0 : ℝ) 1, D.cert.defect q σ =ᵐ[volume] defect q σ)
    (cap : (Fin k → ℝ) → Fin D.cert.rowCount → ℝ)
    (pairs : ∀ q ∈ D.cert.params, ∀ a,
      OffsetEnclosure.PairingChecks degree (meshRadius D.mesh) 0 (cap q a) (defect q) (D.cert.rowField a))
    (budget : ∀ q ∈ D.cert.params, ∀ ε > 0, allPositive [[], []]
      ((rowBudget D.cert.rowCount).eval (budgetArgs D.cert.rowWeight (cap q) (D.cert.defectRowBound q) ε))) :
    ∀ q ∈ D.cert.params, D.cert.rows (D.cert.defect q) ≤ D.cert.defectRowBound q := by
  intro q hq
  rw [rows_congr_ae D.cert (D.cert.defect q) (defect q) (same q hq)]
  exact rows_le_of_pairing_checks rows (defect q) (cap q) (pairs q hq) (budget q hq)

end
end AlpogeBuckmaster.Translation.DefectRows
