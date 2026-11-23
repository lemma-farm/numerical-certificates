import Auxiliary.AdjointBoundsTotal

namespace AlpogeBuckmaster.Translation.Adjoint

open NumericalCertificates RealNode Breakdown AdjointDefect MeasureTheory
open CellReduction.Instantiation
noncomputable section

private theorem totalPositive_iff (v : Tuple Tensor [R0]) :
    allPositive [[]] v ↔ ∀ o, 0 < v.get .here o := by
  cases v with | cons _ v =>
  cases v
  simp [allPositive, Tuple.get]

theorem adjointDefectTotal_iff (d : ExtendedCertificateData k) (j : Fin k)
    (r : AdjointDefectEntry k) :
    (∀ ε, 0 < ε → allPositive [[]] ((total k).eval (totalArguments d j r ε))) ↔
      r.defectSum d.weight + r.pinCharge d.weight ≤ d.adjointDefect j := by
  rw [← sub_nonneg, nonnegative_iff_positive_slack]
  simp only [totalPositive_iff, total_eval]
  exact ⟨fun h ε hε => h ε hε (fun i => Fin.elim0 i), fun h ε hε _ => h ε hε⟩

attribute [local irreducible] total totalArguments allPositive

/-- The total residual combines bounds for one row. Its input numbers must
bound the potential, free, time and pin terms of that same paper entry. -/
theorem adjointDefectBounded_of_checks (d : ExtendedCertificateData k) (j : Fin k)
    (r : AdjointDefectEntry k)
    (checks : ∀ ε, 0 < ε → allPositive [[]] ((total k).eval (totalArguments d j r ε)))
    (scale_ne_zero : ∀ i ∈ d.adjointSetᶜ, d.scale i ≠ 0)
    (coord_bound : ∀ i, coordRadius d i ≤ r.coordBound i)
    (centre_norms : PotentialNorms r.centrePotential r.centreNumbers)
    (centre_remainder : ∀ q ∈ d.params,
      DualBounded (remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential)
        r.centreNumbers.remainder)
    (fitted_norms : ∀ i ∈ r.fittedSet, PotentialNorms (r.fittedPotential i) (r.fittedNumbers i))
    (fitted_remainder : ∀ i ∈ r.fittedSet,
      DualBounded (remainderField d.weight (r.fittedResidual i) (fun _ _ => 0) (r.fittedPotential i))
        (r.fittedNumbers i).remainder)
    (freeWeight_pos : ∀ i ∈ r.fittedSetᶜ, 0 < r.freeWeight i)
    (freeValue_nonneg : 0 ≤ r.freeValue)
    (freeDual_nonneg : 0 ≤ r.freeDual)
    (free_value : ∀ q ∈ d.params, periodLIntegral (fun σ y =>
      (∑ i ∈ r.fittedSetᶜ, r.freeWeight i * ‖r.free q i σ y‖ ^ 2) * ‖r.field σ y‖ ^ 2) ≤
        ENNReal.ofReal (r.freeValue ^ 2))
    (free_dual : ∃ δ : Fin k → ℝ, (∀ i ∈ r.fittedSetᶜ, ∀ q ∈ d.params,
      DualBounded (fun σ y => transposeApply (fderiv ℝ (r.free q i σ) y) (r.field σ y)) (δ i)) ∧
      ∑ i ∈ r.fittedSetᶜ, r.freeWeight i * δ i ^ 2 ≤ r.freeDual ^ 2)
    (time_dual : DualBounded (timeDerivative r.field) r.timeDual)
    (pinError_nonneg : 0 ≤ r.pinError)
    (pinRound_nonneg : 0 ≤ r.pinRound)
    (pin_error :
      periodLIntegral (fun σ y => ‖∑ l, r.pinCoef l • (r.pins.potential l σ y - r.pins.generator l σ y)‖ ^ 2) ≤
        ENNReal.ofReal (r.pinError ^ 2))
    (pin_round : ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2))
    (pinCoefNorm_nonneg : 0 ≤ r.pinCoefNorm)
    (pinCoef_sq : ∑ l, r.pinCoef l ^ 2 ≤ r.pinCoefNorm ^ 2) :
    AdjointDefectBounded d j r where
  coordBound_adjoint i hi := by simpa only [coordRadius, hi, ite_true] using coord_bound i
  coordBound_stiff i hi := by
    have hscale := scale_ne_zero i hi
    have inactive := Finset.mem_compl.mp hi
    have h := coord_bound i
    simp only [coordRadius, inactive, ite_false] at h
    refine ⟨hscale, ?_⟩
    rw [mul_comm |d.scale i|]
    exact (div_le_iff₀ (abs_pos.mpr hscale)).1 h
  centre_norms := centre_norms
  centre_remainder := centre_remainder
  fitted_norms := fitted_norms
  fitted_remainder := fitted_remainder
  freeWeight_pos := freeWeight_pos
  freeValue_nonneg := freeValue_nonneg
  freeDual_nonneg := freeDual_nonneg
  free_value := free_value
  free_dual := free_dual
  time_dual := time_dual
  pinError_nonneg := pinError_nonneg
  pinRound_nonneg := pinRound_nonneg
  pin_error := pin_error
  pin_round := pin_round
  pinCoef_norm := (Real.sqrt_le_iff).2 ⟨pinCoefNorm_nonneg, pinCoef_sq⟩
  total := (adjointDefectTotal_iff d j r).1 checks

end
end AlpogeBuckmaster.Translation.Adjoint
