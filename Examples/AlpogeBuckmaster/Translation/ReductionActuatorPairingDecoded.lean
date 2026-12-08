import Auxiliary.ReductionActuatorPairingField

namespace AlpogeBuckmaster.Translation.ReductionActuatorPairing
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
open private one from Translation.AppendBlock
open private adjointInput_eval from Translation.ReductionAdjoint
open private shiftInput_eval from Translation.CellConstants
open private gate gate_eq from Auxiliary.StiffNorm

noncomputable section

theorem adjointPrefix_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    adjointPrefix s w = InstantiationCandidate.baseData s.base.base
      (ReductionCandidate.core s.base.base (ReductionAdjoint.reductionData s w)) := by
  let p := ReductionAdjoint.baseData s w
  have hp : (AppendBlock.prefixMap (ReductionAdjoint.width s)
      (AdjointEnclosure.blockWidth (ReductionAdjoint.enclosure s))).eval (.cons w .nil) = .cons p .nil :=
    one _
  rw [adjointPrefix, adjointInput]
  erw [TensorMap.pipeMaps_eval, hp, adjointInput_eval]
  rfl

theorem supportData_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    supportData s w =
      ShapeCandidate.baseData (rows s) (AdjointCandidate.baseData (ReductionAdjoint.enclosure s).base (adjointPrefix s w)) := by
  rw [supportData, supportInput, shapeInput, TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval,
    one ((adjointInput s).eval (.cons w .nil)), one ((AdjointCandidate.baseInput (ReductionAdjoint.enclosure s).base).eval _)]
  rfl

theorem radius_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    radius s w = ActuatorSupport.supportRadius (actuatorLayout s) (supportData s w) := by
  rw [radius, radiusInput, TensorMap.pipeMaps_eval, one ((supportInput s).eval (.cons w .nil))]
  rfl

private theorem frame_once (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s)) :
    ((shapeInput s).pipeMaps (ShapeCandidate.shiftInput (rows s))).eval (.cons w .nil) =
      .cons (RowActuators.shiftTable (rows s) (supportData s w)) .nil := by
  rw [TensorMap.pipeMaps_eval, shapeInput, TensorMap.pipeMaps_eval, one ((adjointInput s).eval (.cons w .nil)),
    one ((AdjointCandidate.baseInput (ReductionAdjoint.enclosure s).base).eval _), shiftInput_eval,
    supportData_eq]
  rfl

theorem target_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (i j : Fin (count s)) :
    target s w i j =
      frameMatrix (Frame.decode (ShiftEnclosure.planes (rows s).rowShift.shift
        (RowActuators.shiftTable (rows s) (supportData s w))) 0) i j := by
  let f := Frame.decode (ShiftEnclosure.planes (rows s).rowShift.shift
    (RowActuators.shiftTable (rows s) (supportData s w))) 0
  rw [target, frameInput, TensorMap.pipeMaps_eval, frame_once]
  change (∑ o : Coord [count s,count s], gate (o 0) i * gate (o 1) j * f o) = f (pairCoord i j)
  rw [sumMatrix]
  change (∑ a : Fin (count s), ∑ b : Fin (count s), gate a i * gate b j * f (pairCoord a b)) = _
  simp [gate_eq, mul_ite, ite_mul]

set_option maxHeartbeats 250000 in
theorem agreements_of_reduction (s : ReductionAdjoint.Layout n) (w : (ReductionAdjoint.certificate s).witness)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val) :
    (∀ i, ActuatorAgreement s w.val i) ∧
      ∀ j, (rows s).rowShift.shift.adjoint j → AdjointAgreement s w.val j := by
  let enclosure := ReductionAdjoint.enclosureWitness s w
  let base := AdjointEnclosure.baseWitness (ReductionAdjoint.enclosure s) enclosure
  have same : base.val = adjointPrefix s w.val :=
    (ReductionAdjoint.enclosure_base s w.val).trans (adjointPrefix_eq s w.val).symm
  constructor
  · intro i
    let shape := CellConstants.shapeWitness (rows s)
      (AdjointCandidate.constantsWitness (ReductionAdjoint.enclosure s).base base)
    let row := ShapeCandidate.baseWitness (rows s) shape
    have sameRow : row.val = supportData s w.val := by
      change ShapeCandidate.baseData (rows s)
        (AdjointCandidate.baseData (ReductionAdjoint.enclosure s).base base.val) = _
      rw [same, supportData_eq]
    let layout := actuatorLayout s
    let compact := ActuatorSupport.fieldWitness layout (RowActuators.actuatorWitness (rows s) row) i
    let field := ProfileField.compactField_base (layout.chart i) (layout.members i) (layout.edge i) compact
    have data : field.val = actuatorData s w.val i := by
      change (((layout.field i).eval (.cons row.val .nil)).get .here) = _
      rw [sameRow]
      rfl
    unfold ActuatorAgreement
    rw [← data]
    exact agree _ _ field
  · intro j hj
    let adjacent := AdjointCandidate.adjointWitness (ReductionAdjoint.enclosure s).base base
    let a := adjointLayout s
    have active : j ∈ AdjointShape.activeSet a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    let field := AdjointShape.fieldWitness a adjacent j active
    have data : field.val = AdjointShape.fieldData a (adjointTable s w.val) j := by
      change AdjointShape.fieldData a (AdjointCandidate.adjointData (ReductionAdjoint.enclosure s).base base.val) j = _
      rw [same]
    change ProfileField.AgreesWithPaper a.chart (a.members j) (AdjointShape.fieldData a (adjointTable s w.val) j)
    rw [← data]
    exact agree _ _ field

set_option maxHeartbeats 250000 in
theorem decodedFrame_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionAdjoint.parameters s) C nE nM)
    (validCount : D.mesh.count = n) (B : ReductionEntries (ReductionAdjoint.parameters s)) (i j : Fin (count s)) :
    target s w i j = (ReductionAdjoint.decodedData s w reps D validCount B).cert.frame i j := by
  erw [target_eq, supportData_eq, adjointPrefix_eq]
  rfl

set_option maxHeartbeats 250000 in
theorem decodedActuator_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionAdjoint.parameters s) C nE nM)
    (validCount : D.mesh.count = n) (B : ReductionEntries (ReductionAdjoint.parameters s)) (i : Fin (count s)) :
    decodedActuator s w i = (ReductionAdjoint.decodedData s w reps D validCount B).cert.actuator i := by
  erw [decodedActuator, actuatorData, supportData_eq, adjointPrefix_eq]
  rfl

theorem decodedAdjoint_eq (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (B : ReductionEntries (ReductionAdjoint.parameters s)) (j : Fin (count s)) :
    let Z := (ReductionAdjoint.reduction s w B).adjointFields
    decodedAdjoint s w j = shapeInfoField Z.params (Z.field j) := by
  unfold decodedAdjoint
  dsimp only
  simp only [adjointTable, adjointPrefix_eq]
  rfl

theorem decodedActive (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (ReductionAdjoint.parameters s) C nE nM)
    (validCount : D.mesh.count = n) (B : ReductionEntries (ReductionAdjoint.parameters s)) (j : Fin (count s))
    (member : j ∈ (ReductionAdjoint.decodedData s w reps D validCount B).cert.adjointSet) :
    (rows s).rowShift.shift.adjoint j :=
  (Finset.mem_filter.mp (show j ∈ ShiftEnclosure.adjoints (rows s).rowShift.shift from member)).2

end
end AlpogeBuckmaster.Translation.ReductionActuatorPairing
