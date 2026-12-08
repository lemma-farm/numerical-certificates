import Auxiliary.CertificateScalarsPeriod
import Translation.CertificateScalarsData
import Translation.CertificateScalarsLocal

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open RowActuators (Layout)
open scoped ENNReal
open MeasureTheory
noncomputable section

structure DomainFrame (d : ExtendedCertificateData k) : Prop where
  radius_nonneg : ∀ j ∈ d.adjointSet, 0 ≤ d.radius j
  scale_ne_zero : ∀ j, d.scale j ≠ 0
  period_le : ∀ q ∈ d.params, d.period q ≤ d.periodMax
  twist_mem : d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries)
  frame_unit : IsUnit d.frame
  stiff_norm : ∀ x : Fin k → ℝ, ∑ j ∈ d.adjointSetᶜ, (∑ i, d.frame i j * x i) ^ 2 ≤
    d.stiffNorm ^ 2 * ∑ i, x i ^ 2

attribute [local irreducible] Region.Mem

/-- The signs, period cap and frame checks use the whole decoded parameter domain. -/
theorem domainFrame (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (half : decodeTwist (value s w.val .twist) = 2 → ∃ Q, (Q, (1 / 2 : ℝ)) ∈ D.cert.symmetries) :
    DomainFrame (decodedData s w.val reps D count F).cert := by
  let t := s.rowShift.shift
  let d := (decodedData s w.val reps D count F).cert
  let shift := shiftWitness s w
  have signs := ShiftEnclosure.parameter_signs t shift
  have frame := ShiftEnclosure.frame_clauses t shift d
  have period : ∀ q ∈ d.params, d.period q ≤ d.periodMax := by
    intro q hq
    apply period_le_of_passes s (shapeWitness s w) _ D.cert q hq
    intro x hx
    have pass := w.property x hx
    simp only [certificate, Region.inter_mem] at pass
    exact pass.2.2
  refine ⟨signs.1, signs.2, period, ?_, frame.1, frame.2⟩
  exact twist_mem (decodeTwist_cases _) half

/-- The field estimates that do not follow from scalar, domain or finite budget tests. -/
structure Analytic (d : ExtendedCertificateData k) : Prop where
  actuator_norm : ∑ i, periodLIntegral (fun σ y => ‖d.actuator i σ y‖ ^ 2) ≤
    ENNReal.ofReal (d.actuatorBound ^ 2)
  defect_l2 : ∀ q ∈ d.params,
    periodLIntegral (fun σ y => ‖d.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound q ^ 2)
  defect_rows : ∀ q ∈ d.params, d.rows (d.defect q) ≤ d.defectRowBound q
  adjoint_l2 : ∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
    ∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)
  nontrivial : ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
    (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal

/-- Assemble the paper's clauses. The parameter tests use the paper's actual
target gaps and actuator–adjoint error vectors, so their enclosures stay explicit. -/
theorem of_clauses {D : CellLayerData k C nE nM}
    {X : Instance.InstanceData k C nE nM} {N : CoerciveNumbers} {B : ReductionEntries k}
    (scalars : ScalarBoundsOn D X N B) (domain : DomainFrame D.cert)
    (parameters : ParameterClauses D.cert) (analytic : Analytic D.cert) : CertificateClauses D.cert where
  radius_nonneg := domain.radius_nonneg
  stiffRadius_nonneg := scalars.stiffRadius_nonneg
  scale_ne_zero := domain.scale_ne_zero
  weight_le_weightMax := scalars.weight_le_weightMax
  multiplierWeight_pos := scalars.multiplierWeight_pos
  coerciveL2_nonneg := scalars.coerciveL2_nonneg
  coercivePin_nonneg := scalars.coercivePin_nonneg
  rowBound_nonneg := scalars.rowBound_nonneg
  gapSize_nonneg := scalars.gapSize_nonneg
  formShift_nonneg := scalars.formShift_nonneg
  transfer_lt := scalars.transfer_lt
  coerciveTotal_ge := scalars.coerciveTotal_ge
  coerciveTotal_pos := scalars.coerciveTotal_pos
  actuatorBound_nonneg := scalars.actuatorBound_nonneg
  modelFormBound_nonneg := scalars.modelFormBound_nonneg
  formBound_ge := scalars.formBound_ge
  sizeBound_nonneg := scalars.sizeBound_nonneg
  supBound_pos := scalars.supBound_pos
  period_le := domain.period_le
  twist_pos := scalars.twist_pos
  twist_mem := domain.twist_mem
  actuator_norm := analytic.actuator_norm
  defect_nonneg := parameters.defect_nonneg
  defect_l2 := analytic.defect_l2
  defect_rows := analytic.defect_rows
  defect_le := parameters.defect_le
  size := parameters.size
  small_first := scalars.small_first
  small_second := scalars.small_second
  small_third := scalars.small_third
  frame_unit := domain.frame_unit
  adjoint_l2 := analytic.adjoint_l2
  adjointL2_nonneg := parameters.adjointL2_nonneg
  adjointDefect_nonneg := parameters.adjointDefect_nonneg
  adjointQuad_nonneg := parameters.adjointQuad_nonneg
  adjoint_inclusion := parameters.adjoint_inclusion
  stiffNorm_nonneg := scalars.stiffNorm_nonneg
  stiff_norm := domain.stiff_norm
  stiff_offset := parameters.stiff_offset
  stiff_inclusion := scalars.stiff_inclusion
  nontrivial := analytic.nontrivial

theorem certificateClauses_of_witness (s : Layout n) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters)
    (half : decodeTwist (value s w.val .twist) = 2 → ∃ Q, (Q, (1 / 2 : ℝ)) ∈ D.cert.symmetries) :
    let d := (decodedData s w.val reps D count F).cert
    ParameterChecks d → Analytic d → CertificateClauses d := by
  intro d tests analytic
  exact of_clauses (scalarBounds s w reps D count F X N B) (domainFrame s w reps D count F half)
    (parameterClauses_of_checks tests) analytic

/-- The mode class supplies the half-step symmetry for twist two. -/
theorem certificateClauses_of_modeClass (s : Layout n) (w : (certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters)
    (modeClass : Bridge.IsModeClass D.cert.symmetries ProfileKey.azimuthOrder) :
    let d := (decodedData s w.val reps D count F).cert
    ParameterChecks d → Analytic d → CertificateClauses d :=
  certificateClauses_of_witness s w reps D count F X N B (fun _ => half_mem_of_modeClass modeClass)

end
end AlpogeBuckmaster.Translation.CertificateScalars
