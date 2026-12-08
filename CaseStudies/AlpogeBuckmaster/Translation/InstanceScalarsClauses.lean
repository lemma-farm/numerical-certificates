import Translation.InstanceScalarsPairings
import Translation.InstanceScalarsBounds
import Translation.InstanceScalarsDefect
import Translation.InstanceScalarsStiff
import Translation.ReductionDefectRows
import Translation.CertificateScalarsIntegration
import Translation.AdjointDefectSigns

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
noncomputable section

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

/-- Assemble the paper's scalar clauses using the full decoded instance and the
additional budget, energy, pairing, and row tests attached to its scalar projection. -/
theorem certificateClauses_of_domain
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val)
    (F : GivenShapeEntry (parameters s)) (N : CoerciveNumbers)
    (domain : CertificateScalars.DomainFrame (decodedData s w reps D count B).cert)
    (eval : ReductionDefectEnergy.Eval s.base) (degree rowDegree : ℕ)
    (v : (ReductionDefectPairing.certificate s.base eval degree).witness)
    (same : DefectBudgetAgreement s w reps D count B
      (ReductionDefectEnergy.baseData s.base (ReductionDefectPairing.baseWitness s.base eval degree v).val))
    (stiff : (ReductionScalarsStiff.certificate s.base).witness)
    (stiff_same : stiff.val = projectedData s w.val) :
    let E := decodedData s w reps D count B
    let d := E.cert
    let u := (ReductionDefectPairing.baseWitness s.base eval degree v).val
    ReductionDefectEnergy.Evaluates s.base eval u d →
    DefectRows.NormalizedChecks E (ReductionDefectEnergy.evaluatedDefect s.base eval u) rowDegree →
    (∀ j ∈ d.adjointSet, ∀ ε > 0, allPositive [[]]
      ((CertificateScalars.adjointInclusion (parameters s)).eval
        (CertificateScalars.adjointInclusionArgsFor d j (fun i => ReductionActuatorPairing.cap s.base degree (ReductionDefectPairing.pairingWitness s.base eval degree v).val i j) ε))) →
    (∀ j ∈ d.adjointSet, 0 ≤ d.adjointDefect j) →
    CertificateClauses d := by
  intro E d u evaluation rows inclusion defectSigns
  let A := CertificateScalars.ambientData (shape s) (rawShape s w.val) D
  have base := (InstanceData.Reduction.instance_of_witness regularity agree s (instanceWitness s w) reps A count N B).1
  have scalars := scalarBounds s w reps D count N B
  let support := actuator_support s w reps D count B regularity F
  let energy := actuator_energy s w reps D count B agree F
  have scalar_eq : (ReductionDefectPairing.scalarWitness s.base eval degree v).val = projectedData s w.val := same.base_eq
  let pairings := actuator_pairings s w reps D count B eval degree v scalar_eq agree inclusion
  have rowBound :
      ∀ q ∈ d.params, d.rows (d.defect q) ≤ d.defectRowBound q := by
    apply rows.sound base.base.row_instance
      (fun q _ => ReductionDefectEnergy.evaluatedDefect_measurable s.base eval u q)
    intro q hq σ hσ
    exact Filter.EventuallyEq.symm (evaluation q hq σ hσ)
  have tests := ActuatorPairing.parameterChecks_of_pairings pairings base.base.instantiation.2.2
    support energy.radius_nonneg scalars.sizeBound_nonneg scalars.multiplierWeight_pos
    (fun q hq => defect_size s w reps D count B (ReductionDefectPairing.budgetWitness s.base eval degree v) same q hq)
    (fun j hj => (CertificateScalars.adjointSigns_iff d j).mpr
      ⟨base.adjointL2_nonneg j hj, defectSigns j hj,
        AdjointDefect.quadratic_allowance_nonneg scalars.weight_pos.le
          base.adjoint_quadratic j hj⟩)
    (fun q hq => (CertificateScalars.stiffOffsetAt_iff d q).mpr (stiffOffset s w reps D count B stiff stiff_same q hq))
  exact CertificateScalars.of_clauses scalars domain (CertificateScalars.parameterClauses_of_checks tests)
    ⟨ActuatorEnergy.actuator_norm support energy, defect_norm s w reps D count B eval (ReductionDefectPairing.baseWitness s.base eval degree v)
      same evaluation, rowBound, base.adjoint_l2, nontrivial s w reps D count B⟩

end

end
end AlpogeBuckmaster.Translation.InstanceScalars
