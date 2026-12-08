import Auxiliary.OffsetEnclosure
import Auxiliary.ShiftPoints
import Translation.CellIntegral
import Translation.DefectFields
import Translation.Offset

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates MeasureTheory Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open ShiftEnclosure (vectorTensor)
open private inner_coord from Translation.DefectFieldsCoordinates
noncomputable section

/-- Coefficients and error for a time polynomial approximating the spatial pairing
density throughout the matching ball. The moments are computed from those same
coefficients. -/
structure PairingChecks (n : ℕ) (r target bound : ℝ) (F M : ℝ → Space → Space) where
  coefficients : Tensor (CellIntegral.Coeff n)
  error : ℝ
  spatialIntegrable : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
    IntegrableOn (fun y => inner ℝ (F t y) (M t y)) (Metric.closedBall (0 : Space) r)
  timeIntegrable : IntervalIntegrable
    (fun t => ∫ y in Metric.closedBall (0 : Space) r, inner ℝ (F t y) (M t y)) volume 0 1
  pointwise : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y ∈ Metric.closedBall (0 : Space) r,
    ∀ ε > 0, 0 < pairingAt coefficients t (vectorTensor (F t y)) (vectorTensor (M t y)) error ε
  budget : ∀ ε > 0, 0 < pairingCost coefficients r target error bound ε

/-- The error bound for the ball pairing follows from the point evaluations,
the exact polynomial moment and the cost residual. -/
theorem PairingChecks.bound_pairing {n : ℕ} {r target bound : ℝ} {F M : ℝ → Space → Space}
    (h : PairingChecks n r target bound F M) (hr : 0 ≤ r) :
    |ballPairing r F M - target| ≤ bound := by
  let V := r^3 * (Real.pi * 4 / 3)
  have test (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (y : Space)
      (hy : y ∈ Metric.closedBall (0 : Space) r) :
      |inner ℝ (F t y) (M t y) - CellIntegral.poly h.coefficients t| ≤ h.error := by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    simpa only [pairingAt_eval, inner_coord, vectorTensor, vecCoord, Fin.cases_zero] using h.pointwise t ht y hy ε hε
  obtain ⟨lo, up⟩ := CellIntegral.ballPairing_of_pointwise h.coefficients hr F M
    h.spatialIntegrable h.timeIntegrable test
  have density : |ballPairing r F M - V * CellIntegral.mass h.coefficients| ≤ V * h.error := by
    apply abs_le.mpr
    change V * (CellIntegral.mass h.coefficients - h.error) ≤ ballPairing r F M at lo
    change ballPairing r F M ≤ V * (CellIntegral.mass h.coefficients + h.error) at up
    rw [mul_sub] at lo
    rw [mul_add] at up
    constructor
    · linarith only [lo]
    · linarith only [up]
  have remaining : V * h.error + |V * CellIntegral.mass h.coefficients - target| ≤ bound := by
    have hslack : 0 ≤ bound - |V * CellIntegral.mass h.coefficients - target| - V * h.error := by
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa only [pairingCost_eval, V] using h.budget ε hε
    linarith only [hslack]
  calc
    |ballPairing r F M - target| =
        |(ballPairing r F M - V * CellIntegral.mass h.coefficients) +
          (V * CellIntegral.mass h.coefficients - target)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ bound := (add_le_add density le_rfl).trans remaining

/-- A common exterior height and cost for a family of fields. The sign and
energy check is independent of whether the index set is empty. -/
structure TailChecks {ι : Type*} (S : Set ι) (r bound : ℝ) (F : ι → ℝ → Space → Space) where
  height : ℝ
  pointwise : ∀ i ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y : Space, r < ‖y‖ →
    ∀ ε > 0, 0 < tailAt (vectorTensor (F i t y)) ‖y‖ r height ε
  budget : ∀ ε > 0, allPositive [[], [], []] (tailCost r height bound ε)

private theorem TailChecks.budget_bounds {ι : Type*} {S : Set ι} {r bound : ℝ}
    {F : ι → ℝ → Space → Space} (h : TailChecks S r bound F) :
    0 ≤ h.height ∧ 0 ≤ bound ∧ 4 * Real.pi * (h.height^2 * r^3) ≤ bound^2 := by
  have pass (ε : ℝ) (hε : 0 < ε) :
      0 < h.height + ε ∧ 0 < bound + ε ∧ 0 < bound^2 - 4 * Real.pi * (h.height^2 * r^3) + ε := by
    have hit := h.budget ε hε
    rw [tailCost_eval] at hit
    exact ⟨hit.1 scalarCoord, hit.2.1 scalarCoord, hit.2.2.1 scalarCoord⟩
  exact ⟨(nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).1),
    (nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).2.1),
    sub_nonneg.mp ((nonnegative_iff_positive_slack _).2 (fun ε hε => (pass ε hε).2.2))⟩

theorem TailChecks.bound_nonneg {ι : Type*} {S : Set ι} {r bound : ℝ}
    {F : ι → ℝ → Space → Space} (h : TailChecks S r bound F) : 0 ≤ bound :=
  h.budget_bounds.2.1

/-- The inverse-square continuation gives the exterior energy bound over one
period. The proof uses the same radius in the tested decay and the integration. -/
theorem TailChecks.exterior_energy {ι : Type*} {S : Set ι} {r bound : ℝ}
    {F : ι → ℝ → Space → Space} (h : TailChecks S r bound F) (hr : 0 < r) {i : ι} (hi : i ∈ S) :
    periodLIntegral (fun t y => if r < ‖y‖ then ‖F i t y‖ ^ 2 else 0) ≤ ENNReal.ofReal (bound^2) := by
  let exterior : Set Space := {y | r < ‖y‖}
  have hm : MeasurableSet exterior :=
    measurableSet_lt measurable_const continuous_norm.measurable
  have test (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (y : Space) (hy : r < ‖y‖) :
      0 ≤ ‖F i t y‖ ∧ ‖F i t y‖ ≤ h.height * (r / ‖y‖)^2 := by
    refine ⟨norm_nonneg _, sub_nonneg.mp ?_⟩
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have res := h.pointwise i hi t ht y hy ε hε
    rw [tailAt_eval] at res
    change 0 < h.height * (r / ‖y‖)^2 - Real.sqrt (∑ j, (F i t y j)^2) + ε at res
    simpa only [← EuclideanSpace.real_norm_sq_eq, Real.sqrt_sq (norm_nonneg (F i t y))] using res
  have spaceBound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (∫⁻ y, ENNReal.ofReal (if r < ‖y‖ then ‖F i t y‖ ^ 2 else 0)) ≤ ENNReal.ofReal (bound^2) := by
    have eq : (fun y => ENNReal.ofReal (if r < ‖y‖ then ‖F i t y‖ ^ 2 else 0)) =
        exterior.indicator (fun y => ENNReal.ofReal (‖F i t y‖ ^ 2)) := by
      funext y
      by_cases hy : r < ‖y‖ <;> simp [exterior, hy]
    rw [eq, lintegral_indicator hm]
    refine (ShiftEnclosure.exteriorBudget 2 (by decide) r h.height hr h.budget_bounds.1
      (fun y => ‖F i t y‖) (test t ht)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    simpa using h.budget_bounds.2.2
  unfold periodLIntegral
  calc
    _ ≤ ∫⁻ _ in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (bound^2) :=
      setLIntegral_mono' measurableSet_Icc spaceBound
    _ = _ := by simp [lintegral_const, Real.volume_Icc]

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
