import Translation.AdjointDefectRowBudgets

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure

open NumericalCertificates RealNode Breakdown Breakdown.AdjointDefect
open Breakdown.CellReduction.Instantiation
noncomputable section

set_option maxHeartbeats 1600000

attribute [local irreducible] rowBudgets AdjointDefectScalars.dualBound periodLIntegral DualBounded
  Adjoint.total Adjoint.totalArguments freeBudget freeArgs pinBudget pinArgs allPositive

/-- Apply the existing field estimates and the checked scalar region to the
same row. Individual free-dual caps are taken from the same block as the
free quadratic budget. -/
theorem adjoint_defect_of_budgets
    (b : BudgetLayout P k) (w : Tensor P) (d : ExtendedCertificateData k)
    (j : Fin k) (r : AdjointDefectEntry k)
    (same : BudgetMatches b w d j r)
    (budgets : ∀ ε > 0, (rowBudgets b j).Mem w (.cons (fun _ => ε) .nil))
    (scale : ∀ i ∈ d.adjointSetᶜ, d.scale i ≠ 0)
    (theta : EnergyChecks w m (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => ‖r.centrePotential.theta σ y‖^2) r.centreNumbers.theta)
    (phi : EnergyChecks w m (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => matSq (fderiv ℝ (r.centrePotential.phi σ) y)) r.centreNumbers.phiGrad)
    (flux : EnergyChecks w m (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => matSq (r.centrePotential.flux σ y)) r.centreNumbers.flux)
    (centre_nonneg : 0 ≤ r.centreNumbers.remainder)
    (centre : ∀ q ∈ d.params,
      DualBounded (remainderField d.weight (r.centreResidual q) r.pinFlux r.centrePotential)
        r.centreNumbers.remainder)
    (free_value : EnergyChecks w m d.params (fun q σ y =>
      (∑ i, r.freeWeight i * ‖r.free q i σ y‖^2) * ‖r.field σ y‖^2) r.freeValue)
    (free_dual : ∀ i q, q ∈ d.params →
      DualBounded (fun σ y => transposeApply (fderiv ℝ (r.free q i σ) y) (r.field σ y))
        (AdjointDefectScalars.dualBound b.scalars w j i))
    (time : DualBounded (timeDerivative r.field) r.timeDual)
    (pin_error : EnergyChecks w m (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => ‖∑ l, r.pinCoef l • (r.pins.potential l σ y - r.pins.generator l σ y)‖^2) r.pinError)
    (pin_round_nonneg : 0 ≤ r.pinRound)
    (pin_round : ∀ c : Fin k → ℝ,
      periodLIntegral (fun σ y => matSq (∑ l, c l • (d.pin l σ y - fderiv ℝ (r.pins.potential l σ) y))) ≤
        ENNReal.ofReal (r.pinRound ^ 2 * ∑ l, c l ^ 2)) :
    AdjointDefectBounded d j r := by
  let c := AdjointDefectScalars.dualBound b.scalars w j
  have checks := rowBudgets_of_checks b w d j r same budgets
  have total : ∀ ε > 0, allPositive [[]] ((Adjoint.total k).eval (Adjoint.totalArguments d j r ε)) :=
    checks.2.2.1
  let core : RowChecksCore w m d j r :=
    @RowChecksCore.mk k P w m d j r theta phi flux free_value c pin_error checks.1 checks.2.1 total
  let h : RowSecantChecks w m d j r :=
    @RowSecantChecks.mk k P w m d j r core centre_nonneg centre free_dual time pin_round_nonneg pin_round
  exact h.sound same.fitted scale checks.2.2.2

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
