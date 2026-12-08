import Auxiliary.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode MeasureTheory Breakdown
open scoped ENNReal
noncomputable section

/-- The period bound depends only on the spatial density almost everywhere.
This allows chart derivatives to be evaluated away from knots and the axis. -/
theorem period_energy_ae (s : EnergyLayout P m k) (w : (energyCertificate s).witness)
    (q : Fin k → ℝ) (f : ℝ → Space → ℝ)
    (origin : vectorEntry (read s.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read s.knots w.val) i < vectorEntry (read s.knots w.val) (i+1))
    (density_le : ∀ σ ∈ Set.Icc (0 : ℝ) 1,
      ∀ᵐ y : Space ∂volume, f σ y ≤ ‖sampleVector s w.val q σ y‖^2) :
    periodLIntegral f ≤ ENNReal.ofReal ((cap s w.val)^2) := by
  let g σ y := min (f σ y) (‖sampleVector s w.val q σ y‖^2)
  have heq : periodLIntegral f = periodLIntegral g := by
    unfold periodLIntegral
    apply setLIntegral_congr_fun measurableSet_Icc
    intro σ hσ
    apply lintegral_congr_ae
    filter_upwards [density_le σ hσ] with y hy
    rw [show g σ y = f σ y from min_eq_left hy]
  rw [heq]
  exact period_energy s w q g origin ordered (fun _ _ _ => min_le_right _ _)

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
