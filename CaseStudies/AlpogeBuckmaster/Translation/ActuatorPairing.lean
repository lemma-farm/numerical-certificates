import Auxiliary.ActuatorPairing
import Translation.ActuatorEnergySupport
import Translation.CertificateScalars
import Translation.OffsetEnclosure

namespace AlpogeBuckmaster.Translation.ActuatorPairing

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open OffsetEnclosure
noncomputable section

/-- One finite polynomial per actuator and active adjoint suffices. The
decoded adjoint field is independent of the parameter throughout the box. -/
structure Checks (n : ℕ) (H : ℝ) (d : ExtendedCertificateData k) (Z : AdjointShapeEntry k) where
  cap : Fin k → Fin k → ℝ
  pairing : ∀ j ∈ d.adjointSet, ∀ i, PairingChecks n H (d.frame i j) (cap i j)
    (d.actuator i) (shapeInfoField Z.params (Z.field j))
  inclusion : ∀ j ∈ d.adjointSet, ∀ ε : ℝ, 0 < ε → allPositive [[]]
    ((CertificateScalars.adjointInclusion k).eval
      (CertificateScalars.adjointInclusionArgsFor d j (fun i => cap i j) ε))

theorem Checks.error_component_le {D : CellLayerData k C nE nM} {F : GivenShapeEntry k} {Z : AdjointShapeEntry k}
    {H : ℝ} {n : ℕ} (checks : Checks n H D.cert Z)
    (adjoint : IsAdjointShapeEntry D Z) (support : ActuatorSupportFacts D F H) (hH : 0 ≤ H)
    {j : Fin k} (hj : j ∈ D.cert.adjointSet) (q : Fin k → ℝ) (i : Fin k) :
    |D.cert.actuatorAdjointError q j i| ≤ checks.cap i j := by
  unfold ExtendedCertificateData.actuatorAdjointError
  rw [adjoint.adjoint_eq j hj q, periodPairing_eq_ballPairing_of_left (ActuatorEnergy.actuator_zero_outside support hH i)]
  exact (checks.pairing j hj i).bound_pairing hH

private theorem vecNorm_le_of_abs_le {f cap : Fin k → ℝ} (h : ∀ i, |f i| ≤ cap i) :
    vecNorm f ≤ vecNorm cap := by
  unfold vecNorm
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  calc
    f i ^ 2 = |f i| ^ 2 := (sq_abs _).symm
    _ ≤ cap i ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i) _

theorem Checks.error_norm_le {D : CellLayerData k C nE nM} {F : GivenShapeEntry k} {Z : AdjointShapeEntry k}
    {H : ℝ} {n : ℕ} (checks : Checks n H D.cert Z)
    (adjoint : IsAdjointShapeEntry D Z) (support : ActuatorSupportFacts D F H) (hH : 0 ≤ H)
    {j : Fin k} (hj : j ∈ D.cert.adjointSet) (q : Fin k → ℝ) :
    vecNorm (D.cert.actuatorAdjointError q j) ≤ vecNorm (fun i => checks.cap i j) :=
  vecNorm_le_of_abs_le (checks.error_component_le adjoint support hH hj q)

/-- Test the upper caps in the inclusion residual. Monotonicity in the pairing
error norm gives the actual clause without identifying a numerical approximation
with any exact period integral. -/
theorem Checks.adjoint_inclusion {D : CellLayerData k C nE nM} {F : GivenShapeEntry k} {Z : AdjointShapeEntry k}
    {H : ℝ} {n : ℕ} (checks : Checks n H D.cert Z)
    (adjoint : IsAdjointShapeEntry D Z) (support : ActuatorSupportFacts D F H) (hH : 0 ≤ H)
    (hsize : 0 ≤ D.cert.sizeBound) (hmultiplier : 0 < D.cert.multiplierWeight)
    {j : Fin k} (hj : j ∈ D.cert.adjointSet) (q : Fin k → ℝ) :
    let d := D.cert
    d.adjointQuad j * (2 * d.sizeBound) ^ 2 + 2 * d.sizeBound * Real.sqrt (d.adjointDefect j ^ 2
      + (vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight) ^ 2) + d.adjointOffset j ≤
      |d.scale j| * d.radius j := by
  intro d
  have norm_le := checks.error_norm_le adjoint support hH hj q
  have quotient_nonneg : 0 ≤ vecNorm (d.actuatorAdjointError q j) / d.multiplierWeight :=
    div_nonneg (Real.sqrt_nonneg _) hmultiplier.le
  have square := pow_le_pow_left₀ quotient_nonneg (div_le_div_of_nonneg_right norm_le hmultiplier.le) 2
  have root := Real.sqrt_le_sqrt (add_le_add (le_refl (d.adjointDefect j ^ 2)) square)
  have factor : 0 ≤ 2 * d.sizeBound := mul_nonneg (by norm_num) hsize
  have checked := (CertificateScalars.adjointInclusionFor_iff d j (fun i => checks.cap i j)).1
    (checks.inclusion j hj)
  exact (add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left root factor)) (le_refl _)).trans checked

/-- This supplies the inclusion test field of `CertificateScalars.ParameterChecks`
on the same paper data that is fed to the scalar decoder. -/
theorem Checks.parameter_inclusion {D : CellLayerData k C nE nM} {F : GivenShapeEntry k} {Z : AdjointShapeEntry k}
    {H : ℝ} {n : ℕ} (checks : Checks n H D.cert Z)
    (adjoint : IsAdjointShapeEntry D Z) (support : ActuatorSupportFacts D F H) (hH : 0 ≤ H)
    (hsize : 0 ≤ D.cert.sizeBound) (hmultiplier : 0 < D.cert.multiplierWeight) :
    ∀ j ∈ D.cert.adjointSet, ∀ q ∈ D.cert.params, ∀ ε : ℝ, 0 < ε → allPositive [[]]
      ((CertificateScalars.adjointInclusion k).eval (CertificateScalars.adjointInclusionArgs D.cert q j ε)) := by
  intro j hj q _
  exact (CertificateScalars.adjointInclusion_iff D.cert q j).2
    (checks.adjoint_inclusion adjoint support hH hsize hmultiplier hj q)

theorem parameterChecks_of_pairings {D : CellLayerData k C nE nM} {F : GivenShapeEntry k}
    {Z : AdjointShapeEntry k} {H : ℝ} {n : ℕ} (checks : Checks n H D.cert Z)
    (adjoint : IsAdjointShapeEntry D Z) (support : ActuatorSupportFacts D F H) (hH : 0 ≤ H)
    (hsize : 0 ≤ D.cert.sizeBound) (hmultiplier : 0 < D.cert.multiplierWeight)
    (defect : ∀ q ∈ D.cert.params, ∀ ε : ℝ, 0 < ε →
      allPositive [[], [], [], []] ((CertificateScalars.defectSize k).eval
        (CertificateScalars.defectSizeArgs D.cert q ε)))
    (signs : ∀ j ∈ D.cert.adjointSet, ∀ ε : ℝ, 0 < ε →
      allPositive [[], [], []] (CertificateScalars.adjointSigns.eval
        (CertificateScalars.adjointSignsArgs D.cert j ε)))
    (stiff : ∀ q ∈ D.cert.params, ∀ ε : ℝ, 0 < ε → allPositive [[]]
      (CertificateScalars.stiffOffsetAt D.cert q ε)) :
    CertificateScalars.ParameterChecks D.cert :=
  ⟨defect, signs, checks.parameter_inclusion adjoint support hH hsize hmultiplier, stiff⟩

end
end AlpogeBuckmaster.Translation.ActuatorPairing
