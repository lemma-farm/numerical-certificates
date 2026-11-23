import Auxiliary.AdjointDefectEnclosure

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect MeasureTheory
noncomputable section

/-- With the same radial norm envelope, the compared field can agree with
its sample almost everywhere on each time slice. -/
theorem period_energy_ae (s : EnergyLayout P m k) (w : (energyCertificate s).witness)
    (q : Fin k → ℝ) (f : ℝ → Space → ℝ)
    (origin : vectorEntry (read s.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read s.knots w.val) i <
      vectorEntry (read s.knots w.val) (i+1))
    (density_le : ∀ σ ∈ Set.Icc (0 : ℝ) 1, ∀ᵐ y ∂volume,
      f σ y ≤ ‖sampleVector s w.val q σ y‖^2) :
    periodLIntegral f ≤ ENNReal.ofReal ((cap s w.val)^2) := by
  refine le_trans ?_ (period_energy s w q (fun σ y => ‖sampleVector s w.val q σ y‖^2)
    origin ordered (fun _ _ _ => le_rfl))
  unfold periodLIntegral
  refine setLIntegral_mono' measurableSet_Icc fun σ hσ => lintegral_mono_ae ?_
  exact (density_le σ hσ).mono fun y hy => ENNReal.ofReal_le_ofReal hy

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
