import Translation.InstanceScalarsAnalytic
import Translation.ReductionActuatorPairingDecoded
import Translation.ActuatorEnergy

namespace AlpogeBuckmaster.Translation.InstanceScalars
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open InstanceData.Reduction (Layout parameters)
open private root_aligned from Translation.InstanceScalarsNontrivial
open private admits from Translation.InstanceScalars
noncomputable section

def actuatorRow (s : Layout n width c e m) (w : Tensor (Data s)) : Tensor (RowActuators.Data (shape s)) :=
  ShapeCandidate.baseData (shape s) (rawShape s w)

private def actuatorRowWitness (s : Layout n width c e m) (w : (certificate s).witness) :
    (RowActuators.certificate (shape s)).witness :=
  ShapeCandidate.baseWitness (shape s)
    (CellConstants.shapeWitness (shape s) (ReductionScalars.cellWitness s.base (rootWitness s w)))

private theorem actuatorRowWitness_value (s : Layout n width c e m) (w : (certificate s).witness) :
    (actuatorRowWitness s w).val = actuatorRow s w.val := by
  change ShapeCandidate.baseData (shape s) (ReductionScalars.cellWitness s.base (rootWitness s w)).val = _
  exact congrArg (ShapeCandidate.baseData (shape s)) (shape_shared s w)

private theorem actuator_row (s : Layout n width c e m) (w : (certificate s).witness) :
    ReductionActuatorPairing.supportData s.base (rootWitness s w).val = actuatorRow s w.val := by
  erw [ReductionActuatorPairing.supportData_eq, ReductionActuatorPairing.adjointPrefix_eq]
  exact congrArg (ShapeCandidate.baseData (shape s)) (root_aligned s w)

private theorem field_read (s : Layout n width c e m) (w : (certificate s).witness)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (i : Fin (parameters s)) :
    let L := RowActuators.supportLayout (shape s)
    ProfileField.AgreesWithPaper (L.chart i) ((L.members i).map ProfileField.CompactMember.rep)
      (((L.field i).eval (.cons (actuatorRow s w.val) .nil)).get .here) := by
  have h := (ReductionActuatorPairing.agreements_of_reduction s.base (rootWitness s w) agree).1 i
  unfold ReductionActuatorPairing.ActuatorAgreement ReductionActuatorPairing.actuatorData at h
  rw [actuator_row s w] at h
  exact h

section
variable (s : Layout n width c e m) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
  (D : CellLayerData (parameters s) (Fin c) e m) (count : D.mesh.count = n)
  (B : ReductionEntries (parameters s))

private theorem actuator_read (F : GivenShapeEntry (parameters s)) (i : Fin (parameters s)) :
    let entry := ActuatorSupport.shapeEntry (RowActuators.supportLayout (shape s)) (actuatorRow s w.val) F
    (decodedData s w reps D count B).cert.actuator i = shapeInfoField (entry.actuatorParams i) (entry.actuators i) := by
  intro entry
  let v := projectedData s w.val
  let r := ReductionScalars.baseData s.base v
  let A := CertificateScalars.ambientData (shape s) (ReductionScalars.shapeData s.base v)
    (reductionSeed s w D count)
  have countA : A.mesh.count = n := reductionSeed_count s w D count
  have h := ReductionActuatorPairing.decodedActuator_eq s.base r reps A countA B i
  have core := congrArg (fun E : CellLayerData (parameters s) (Fin c) e m => E.cert.actuator i)
    (projected_core s w reps D count B)
  have read : (decodedData s w reps D count B).cert.actuator i =
      ReductionActuatorPairing.decodedActuator s.base r i := core.symm.trans h.symm
  have root : r = (rootWitness s w).val := projected_base s w.val
  rw [root] at read
  refine read.trans ?_
  let L := RowActuators.supportLayout (shape s)
  let c := L.chart i
  let rs := (L.members i).map ProfileField.CompactMember.rep
  let field (u : Tensor (RowActuators.Data (shape s))) :=
    let v := ((L.field i).eval (.cons u .nil)).get .here
    shapeInfoField (ProfileField.shapeParams c rs v) (ProfileField.givenJets c rs v).model
  exact congrArg field (actuator_row s w)

private theorem mesh_read :
    (decodedData s w reps D count B).mesh = RowActuators.decodedMesh (shape s) (actuatorRow s w.val) := by
  change RowActuators.decodedMesh (shape s)
    (ShapeCandidate.baseData (shape s) (ReductionScalars.baseShape s.base (rootWitness s w).val)) = _
  exact congrArg (fun u => RowActuators.decodedMesh (shape s) (ShapeCandidate.baseData (shape s) u))
    (root_aligned s w)

private theorem actuatorBound_read :
    (decodedData s w reps D count B).cert.actuatorBound =
      CertificateScalars.value (shape s) (rawShape s w.val) .actuatorBound := rfl

attribute [local irreducible] Region.Mem decodedData InstanceData.Reduction.certificate

theorem actuator_support
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (F : GivenShapeEntry (parameters s)) :
    let L := RowActuators.supportLayout (shape s)
    let v := actuatorRow s w.val
    ActuatorSupportFacts (decodedData s w reps D count B) (ActuatorSupport.shapeEntry L v F)
      (ActuatorSupport.supportRadius L v) := by
  intro L v
  let u := actuatorRowWitness s w
  have read : u.val = v := actuatorRowWitness_value s w
  have mesh : (decodedData s w reps D count B).mesh = RowActuators.decodedMesh (shape s) u.val :=
    (mesh_read s w reps D count B).trans (congrArg (RowActuators.decodedMesh (shape s)) read.symm)
  rw [← read]
  have support := RowActuators.actuator_support regularity (shape s) u (decodedData s w reps D count B) F mesh
  refine ⟨?_, support.actuatorParams_valid, support.actuators_valid, support.edge_break,
    support.radius_le, support.mesh_covers⟩
  rw [read]
  exact actuator_read s w reps D count B F

/-- Recover the energy check with the actual field and actuator bound of the full instance. -/
def actuator_energy
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (F : GivenShapeEntry (parameters s)) :
    let d := (decodedData s w reps D count B).cert
    let L := RowActuators.supportLayout (shape s)
    ActuatorEnergy.Checks (ActuatorSupport.supportRadius L (actuatorRow s w.val)) d.actuatorBound d.actuator := by
  intro d L
  let base := InstanceData.Reduction.certificate s
  let view := shapeInput s
  have admissible : CertificateScalarsAssembly.Admits (a := baseWidth s) (shape s) base
      (CertificateScalarsAssembly.baseWitness (shape s) view base w).val :=
    admits s (instanceWitness s w).val
  have h := CertificateScalarsAssembly.energyChecks (a := baseWidth s) (shape s) view base w F
    (act := d.actuator) (actuator_read s w reps D count B F) (field_read s w agree) admissible
  have bound : d.actuatorBound = CertificateScalars.value (shape s) (rawShape s w.val) .actuatorBound :=
    actuatorBound_read s w reps D count B
  rw [bound]
  exact h

end

end
end AlpogeBuckmaster.Translation.InstanceScalars
