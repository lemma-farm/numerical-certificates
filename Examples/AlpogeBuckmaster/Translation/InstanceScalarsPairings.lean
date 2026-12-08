import Translation.InstanceScalarsActuator
import Translation.ReductionDefectPairing

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open private actuator_row from Translation.InstanceScalarsActuator
noncomputable section

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

private theorem pairing_radius :
    ReductionActuatorPairing.radius s.base (rootWitness s w).val =
      ActuatorSupport.supportRadius (RowActuators.supportLayout (shape s)) (actuatorRow s w.val) := by
  rw [ReductionActuatorPairing.radius_eq, actuator_row]
  rfl

/-- The pairing suffix checks the actual actuator, adjoint, and frame from the full instance. -/
def actuator_pairings (eval : ReductionDefectEnergy.Eval s.base) (degree : ℕ)
    (v : (ReductionDefectPairing.certificate s.base eval degree).witness)
    (same : (ReductionDefectPairing.scalarWitness s.base eval degree v).val = projectedData s w.val)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs x.val)
    (inclusion : let d := (decodedData s w reps D count B).cert
      ∀ j ∈ d.adjointSet, ∀ ε > 0, allPositive [[]]
        ((CertificateScalars.adjointInclusion (parameters s)).eval
          (CertificateScalars.adjointInclusionArgsFor d j (fun i => ReductionActuatorPairing.cap s.base degree (ReductionDefectPairing.pairingWitness s.base eval degree v).val i j) ε))) :
    ActuatorPairing.Checks degree (ActuatorSupport.supportRadius (RowActuators.supportLayout (shape s)) (actuatorRow s w.val))
      (decodedData s w reps D count B).cert (ReductionAdjoint.reduction s.base (rootWitness s w).val B).adjointFields := by
  let cap := ReductionActuatorPairing.cap s.base degree (ReductionDefectPairing.pairingWitness s.base eval degree v).val
  let scalar := (ReductionDefectPairing.scalarWitness s.base eval degree v).val
  have scalar_eq : scalar = projectedData s w.val := same
  have core_eq : ReductionScalars.coreData s.base scalar reps (reductionSeed s w D count) (reductionSeed_count s w D count) B =
      decodedData s w reps D count B := by
    rw [scalar_eq, projected_core]
  have base_eq : ReductionScalars.baseData s.base scalar = (rootWitness s w).val := by
    rw [scalar_eq, projected_base]
    rfl
  refine ⟨cap, ?_, inclusion⟩
  intro j hj i
  have active : j ∈ (ReductionScalars.coreData s.base scalar reps (reductionSeed s w D count) (reductionSeed_count s w D count) B).cert.adjointSet :=
    core_eq.symm ▸ hj
  have h := ReductionDefectPairing.pairingChecks s.base eval degree v agree reps (reductionSeed s w D count)
    (reductionSeed_count s w D count) B i j active
  change OffsetEnclosure.PairingChecks degree (ReductionActuatorPairing.radius s.base (ReductionScalars.baseData s.base scalar))
    ((ReductionScalars.coreData s.base scalar reps (reductionSeed s w D count) (reductionSeed_count s w D count) B).cert.frame i j) (cap i j)
    ((ReductionScalars.coreData s.base scalar reps (reductionSeed s w D count) (reductionSeed_count s w D count) B).cert.actuator i)
    (shapeInfoField (ReductionAdjoint.reduction s.base (ReductionScalars.baseData s.base scalar) B).adjointFields.params
      ((ReductionAdjoint.reduction s.base (ReductionScalars.baseData s.base scalar) B).adjointFields.field j)) at h
  rwa [core_eq, base_eq, pairing_radius s w] at h

end

end
end AlpogeBuckmaster.Translation.InstanceScalars
