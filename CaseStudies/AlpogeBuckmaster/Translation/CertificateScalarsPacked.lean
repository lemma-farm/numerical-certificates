import Translation.CertificateScalarsAssembly
import Translation.CertificateScalarsIntegration

namespace AlpogeBuckmaster.Translation.CertificateScalarsAssembly

open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem MeasureTheory
open RowActuators (Layout)
open ShapeCandidate (Tests)
open scoped ENNReal
noncomputable section

/-- The additional enclosures are checked against this decoder's exact fields.
An adjoint-prefix witness supplies the L² estimate through
`CertificateScalars.adjointL2_of_enclosure`. -/
structure FieldChecks (D : CellLayerData k C nE nM) (Z : AdjointShapeEntry k) (H : ℝ) where
  pairDegree : ℕ
  rowDegree : ℕ
  actuatorPairing : ActuatorPairing.Checks pairDegree H D.cert Z
  defectRows : CertificateScalars.DefectRowChecks D rowDegree
  radius : ℝ
  far : ℝ
  radius_pos : 0 < radius
  defectInside : DefectL2.Checks D.cert radius far
  defectOutside : OffsetEnclosure.TailChecks D.cert.params radius far D.cert.defect
  adjointL2 : ∀ j ∈ D.cert.adjointSet, ∀ q ∈ D.cert.params, ∀ σ,
    (∫⁻ y, ENNReal.ofReal (‖D.cert.adjoint j q σ y‖ ^ 2)) ≤ ENNReal.ofReal (D.cert.adjointL2 j ^ 2)
  algebra : CertificateScalars.ParameterRemainder D.cert

/-- Recover the paper certificate clauses on an extended candidate. The
scalar tests, actuator energy and nontriviality data come from one packed
witness. The other enclosures use its installed scalar and analytic fields. -/
theorem certificateClauses_of_assembly (s : Layout n)
    (view : TensorMap [CVec a] [ShapeCandidate.Data s]) (base : Certificate (CVec a) (Tests s))
    (w : (certificate s view base).witness) (cell : (CellConstants.certificate s).witness)
    (same : cell.val = shapeData s view w.val) (admit : Admits s base (baseWitness s view base w).val)
    (D : CellLayerData (ActuatorEnergyCandidate.arity s) C nE nM)
    (X : Instance.InstanceData (ActuatorEnergyCandidate.arity s) C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries (ActuatorEnergyCandidate.arity s))
    (modeClass : Bridge.IsModeClass D.cert.symmetries ProfileKey.azimuthOrder)
    (F : GivenShapeEntry (ActuatorEnergyCandidate.arity s))
    (Z : AdjointShapeEntry (ActuatorEnergyCandidate.arity s)) (τ : ℝ)
    (agree : ∀ i, ProfileField.AgreesWithPaper ((RowActuators.supportLayout s).chart i)
      (((RowActuators.supportLayout s).members i).map ProfileField.CompactMember.rep)
      ((((RowActuators.supportLayout s).field i).eval
        (.cons (ShapeCandidate.baseData s (shapeData s view w.val)) .nil)).get .here)) :
    let raw := shapeData s view w.val
    let b := ShapeCandidate.baseData s raw
    let E := CertificateScalars.installData s raw D
    let H := ActuatorSupport.supportRadius (RowActuators.supportLayout s) b
    ActuatorSupportFacts E (ActuatorSupport.shapeEntry (RowActuators.supportLayout s) b F) H →
    IsAdjointShapeEntry E Z → Instance.IsRowInstance E τ → FieldChecks E Z H →
    CertificateClauses E.cert := by
  intro raw b E H support adjoint rows checks
  let u := scalarWitness s view base w cell same admit
  have hu : u.val = raw := same
  let scalar : (CertificateScalars.certificate s).witness := ⟨raw, hu ▸ u.property⟩
  have energy := energyChecks s view base w F support.actuator_eq agree admit
  exact CertificateScalars.certificateClauses_of_shared_checks s scalar D X N B modeClass
    (CertificateScalarsSecants.bounds w.val) (secants s view base w admit)
    support adjoint rows energy checks.actuatorPairing checks.defectRows checks.defectInside
    checks.defectOutside checks.radius_pos checks.adjointL2 checks.algebra

end
end AlpogeBuckmaster.Translation.CertificateScalarsAssembly
