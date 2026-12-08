import Translation.ActuatorEnergy
import Translation.ActuatorPairing
import Translation.AdjointEnclosure
import Translation.CertificateScalarsOverlay
import Translation.DefectRows
import Translation.Nontriviality

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem MeasureTheory
open RowActuators (Layout)
open scoped ENNReal
noncomputable section

/-- The remaining scalar evaluations are made on the actual parameter domain
and active rows. Pairing inclusion is supplied by the separate caps. -/
structure ParameterRemainder (d : ExtendedCertificateData k) : Prop where
  defectSize : ∀ q ∈ d.params, ∀ ε : ℝ, 0 < ε →
    allPositive [[], [], [], []] ((CertificateScalars.defectSize k).eval (defectSizeArgsFor d q 0 ε))
  adjointSigns : ∀ j ∈ d.adjointSet, ∀ ε : ℝ, 0 < ε →
    allPositive [[], [], []] (CertificateScalars.adjointSigns.eval (adjointSignsArgs d j ε))
  stiffOffset : ∀ q ∈ d.params, ∀ ε : ℝ, 0 < ε → allPositive [[]] (stiffOffsetAt d q ε)

/-- The enclosures and aggregate row budget use the same cap at each coordinate. -/
structure DefectRowChecks (D : CellLayerData k C nE nM) (degree : ℕ) where
  cap : (Fin k → ℝ) → Fin D.cert.rowCount → ℝ
  pairing : ∀ q ∈ D.cert.params, ∀ a,
    OffsetEnclosure.PairingChecks degree (DefectRows.meshRadius D.mesh) 0 (cap q a)
      (D.cert.defect q) (D.cert.rowField a)
  budget : ∀ q ∈ D.cert.params, ∀ ε : ℝ, 0 < ε → allPositive [[], []]
    ((DefectRows.rowBudget D.cert.rowCount).eval
      (DefectRows.budgetArgs D.cert.rowWeight (cap q) (D.cert.defectRowBound q) ε))

/-- Lift the checked adjoint L² suffix through an enclosing decoder using its
field, active-set, parameter-domain and bound projections. -/
theorem adjointL2_of_enclosure (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : AdjointEnclosure.Layout n) (w : (AdjointEnclosure.certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (AdjointEnclosure.count s) C nE nM)
    (count : D.mesh.count = n) (F : GivenShapeEntry (AdjointEnclosure.count s))
    (d : ExtendedCertificateData (AdjointEnclosure.count s)) :
    let old := (AdjointEnclosure.decodedData s w.val reps D count F).cert
    d.adjointSet ⊆ old.adjointSet → d.params ⊆ old.params →
    d.adjoint = old.adjoint → d.adjointL2 = old.adjointL2 →
    (∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)) ∧
    (∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j) := by
  intro old active params field bound
  have h := AdjointEnclosure.adjoint_l2 agree s w reps D count F
  refine ⟨?_, ?_⟩
  · intro j hj q hq σ
    rw [field, bound]
    exact h.1 j (active hj) q (params hq) σ
  · intro j hj
    rw [bound]
    exact h.2 j (active hj)

private theorem installedNontriviality (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (b : Tensor Nontriviality.Bounds) (pass : Nontriviality.Passes s.rowShift.shift b (shiftTable s w.val)) :
    let d := (installData s w.val D).cert
    ∀ q ∈ d.params, 4 * d.sizeBound ^ 2 / d.weight <
      (periodLIntegral (fun σ y => matSq (fderiv ℝ (d.profile q σ) y))).toReal := by
  intro d
  let t := s.rowShift.shift
  let shift := shiftWitness s w
  have same : shift.val = shiftTable s w.val := shiftWitness_value s w
  have checks : Nontriviality.Passes t b shift.val := same.symm ▸ pass
  have params : d.params ⊆ (ShiftEnclosure.withParameters t shift.val d).params := by
    rw [same]
    exact fun _ h => h
  have field : ∀ q ∈ d.params, d.profile q = ShiftEnclosure.familyAt t shift.val q := by
    rw [same]
    exact fun _ _ => rfl
  have weight : d.weight = ShiftEnclosure.packedEntry shift.val 0 ScalarField.weight.column := by
    rw [same]
    rfl
  have size : d.sizeBound = ShiftEnclosure.packedEntry shift.val 0 ScalarField.sizeBound.column := by
    rw [same]
    rfl
  exact Nontriviality.nontrivial_of_checks t shift b checks d params field weight size

/-- Assemble the scalar conditions with checked energy and secants and the
three analytic inequalities already proved on the installed fields. -/
theorem certificateClauses_of_analytic_checks (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters)
    (modeClass : Bridge.IsModeClass D.cert.symmetries ProfileKey.azimuthOrder)
    (nontrivial : Tensor Nontriviality.Bounds)
    (secants : Nontriviality.Passes s.rowShift.shift nontrivial (shiftTable s w.val)) :
    let E := installData s w.val D
    let d := E.cert
    ∀ {F : GivenShapeEntry s.rowShift.shift.chart.parameters}
      {Z : AdjointShapeEntry s.rowShift.shift.chart.parameters} {H : ℝ} {pairDegree : ℕ},
    ActuatorSupportFacts E F H → IsAdjointShapeEntry E Z →
    ActuatorEnergy.Checks H d.actuatorBound d.actuator → ActuatorPairing.Checks pairDegree H d Z →
    (∀ q ∈ d.params, periodLIntegral (fun σ y => ‖d.defect q σ y‖ ^ 2) ≤ ENNReal.ofReal (d.defectBound q ^ 2)) →
    (∀ q ∈ d.params, d.rows (d.defect q) ≤ d.defectRowBound q) →
    (∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)) →
    ParameterRemainder d → CertificateClauses d := by
  intro E d F Z H pairDegree support adjoint energy pairings defectL2 defectRows adjointL2 tests
  have scalars := installedScalars s w D X N B
  have domain := installedDomainFrame s w D modeClass
  have defectSizePass : ∀ q ∈ d.params, ∀ ε : ℝ, 0 < ε →
      allPositive [[], [], [], []] ((CertificateScalars.defectSize _).eval (defectSizeArgs d q ε)) := by
    intro q hq ε hε
    have gap : d.targetGap q = 0 := installedTargetGap_eq_zero s w.val D q
    simpa only [defectSizeArgs, gap] using tests.defectSize q hq ε hε
  have parameterChecks := ActuatorPairing.parameterChecks_of_pairings pairings adjoint support
    energy.radius_nonneg scalars.sizeBound_nonneg scalars.multiplierWeight_pos
    defectSizePass tests.adjointSigns tests.stiffOffset
  have nontriviality := installedNontriviality s w D nontrivial secants
  exact of_clauses scalars domain (parameterClauses_of_checks parameterChecks)
    ⟨ActuatorEnergy.actuator_norm support energy, defectL2, defectRows, adjointL2, nontriviality⟩

/-- Assemble all scalar clauses on the installed data. Every field inequality
other than the separately checked adjoint enclosure comes from the raw sample,
pairing, or budget tests on this very data. -/
theorem certificateClauses_of_shared_checks (s : Layout n) (w : (certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters)
    (modeClass : Bridge.IsModeClass D.cert.symmetries ProfileKey.azimuthOrder)
    (nontrivial : Tensor Nontriviality.Bounds)
    (secants : Nontriviality.Passes s.rowShift.shift nontrivial (shiftTable s w.val)) :
    let E := installData s w.val D
    let d := E.cert
    ∀ {F : GivenShapeEntry s.rowShift.shift.chart.parameters}
      {Z : AdjointShapeEntry s.rowShift.shift.chart.parameters} {H τ r far : ℝ} {pairDegree rowDegree : ℕ},
    ActuatorSupportFacts E F H → IsAdjointShapeEntry E Z → Instance.IsRowInstance E τ →
    ActuatorEnergy.Checks H d.actuatorBound d.actuator →
    ActuatorPairing.Checks pairDegree H d Z → DefectRowChecks E rowDegree →
    DefectL2.Checks d r far → OffsetEnclosure.TailChecks d.params r far d.defect → 0 < r →
    (∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
      (∫⁻ y, ENNReal.ofReal (‖d.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (d.adjointL2 j ^ 2)) →
    ParameterRemainder d → CertificateClauses d := by
  intro E d F Z H τ r far pairDegree rowDegree support adjoint rows energy pairings
    defectRows interior exterior hr adjointL2 tests
  exact certificateClauses_of_analytic_checks s w D X N B modeClass nontrivial secants
    support adjoint energy pairings (DefectL2.defect_l2_of_checks interior exterior hr)
    (DefectRows.defect_rows_of_pairing_checks rows defectRows.cap defectRows.pairing defectRows.budget)
    adjointL2 tests

end
end AlpogeBuckmaster.Translation.CertificateScalars
