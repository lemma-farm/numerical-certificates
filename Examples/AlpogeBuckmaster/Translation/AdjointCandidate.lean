import Certificate.AdjointCandidate
import Translation.AdjointShape
import Translation.CellConstants
import Translation.ShapeCandidate

namespace AlpogeBuckmaster.Translation.AdjointCandidate
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
noncomputable section

def baseData (s : Layout n) (w : Tensor (Data s)) : Tensor (ShapeCandidate.Data s.base) :=
  ((baseInput s).eval (.cons w .nil)).get .here

def adjointData (s : Layout n) (w : Tensor (Data s)) : Tensor (AdjointShape.Data (adjointLayout s)) :=
  (adjointView s (.here : Slot [Data s] _)).eval (.cons w .nil)

/-- The base certificate sees the original complex prefix unchanged. -/
theorem baseData_entry (s : Layout n) (w : Tensor (Data s)) (i : Fin (baseWidth s)) :
    baseData s w (vecCoord i) = w (vecCoord (i.castLE (Nat.le_add_right _ _))) :=
  RowFamily.takePrefix_eval (.here : Slot [Data s] _) (.cons w .nil) (Nat.le_add_right _ _) i

/-- The adjoint chart and coefficients read the tail's real coordinates. -/
theorem adjointData_entry (s : Layout n) (w : Tensor (Data s)) (i : Fin (adjointWidth s)) :
    adjointData s w (vecCoord i) =
      (w (vecCoord ⟨baseWidth s+i.val,Nat.add_lt_add_left i.isLt _⟩)).re := by
  let address : Fin (baseWidth s+adjointWidth s) := ⟨baseWidth s+i.val,Nat.add_lt_add_left i.isLt _⟩
  change (∑ u : Coord [baseWidth s+adjointWidth s],
    (((if (u 0).val-((baseWidth s : ℤ)+i.val)=0 then 1 else 0 : ℤ) : ℝ) * (w u).re)) = _
  rw [← Nat.cast_add]
  exact CellRows.endpoint_eval (.here : Slot [Data s] _) (.cons w .nil) address (fun e => Fin.elim0 e)

def decodeAdjoint (s : Layout n) (w : Tensor (Data s)) : AdjointShapeEntry s.base.rowShift.shift.chart.parameters :=
  AdjointShape.decode (adjointLayout s) (adjointData s w)

attribute [local irreducible] Region.Mem

private theorem shared_checks (s : Layout n) (w : Tensor (Data s)) (ε r z v q σ y h) :
    let xs : Tuple Tensor (Tests s) := .cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil)))))))
    (certificate s).conclusion.Mem w xs ↔
      (CellConstants.certificate s.base).conclusion.Mem (baseData s w) xs ∧
      (AdjointShape.certificate (adjointLayout s)).conclusion.Mem (adjointData s w) (.cons ε .nil) := by
  dsimp only
  simp only [certificate, Region.inter_mem]
  unfold Region.Mem
  simp only [TensorMap.pipeMaps_eval]
  rfl

/-- The common prefix still certifies all shape and cell constants facts. -/
def constantsWitness (s : Layout n) (w : (certificate s).witness) : (CellConstants.certificate s.base).witness := by
  refine ⟨baseData s w.val, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs with | cons r xs =>
  cases xs with | cons z xs =>
  cases xs with | cons v xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  exact ((shared_checks s w.val ε r z v q σ y h).mp (w.property _ (by
    unfold Region.Mem at hp ⊢
    exact hp))).1

set_option maxHeartbeats 600000 in
/-- The adjoint witness reads its coefficients from the same packed tensor. -/
def adjointWitness (s : Layout n) (w : (certificate s).witness) :
    (AdjointShape.certificate (adjointLayout s)).witness := by
  refine ⟨adjointData s w.val, ?_⟩
  intro xs hp
  cases xs with | cons ε xs =>
  cases xs
  let tests : Tuple Tensor (Tests s) := .cons ε (.cons (fun _ => 0) (.cons (fun _ => 0)
    (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))))))
  have pre : (certificate s).premise.Mem w.val tests := by
    unfold Region.Mem at hp ⊢
    exact hp
  have pass := w.property tests pre
  exact ((shared_checks s w.val ε (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)
    (fun _ => 0) (fun _ => 0) (fun _ => 0)).mp pass).2

/-- Install the decoded adjoints before the existing cell and shape decoder.
Its parameter projection uses the same static adjoint set. -/
def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.rowShift.shift.chart.parameters) : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM :=
  ShapeCandidate.decodedData s.base (baseData s w) reps
    (AdjointShape.withAdjointData (adjointLayout s) (adjointData s w) D) count F

/-- The active set of the decoded adjoints is exactly the one from the shift layout. -/
theorem decoded_activeSet (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.rowShift.shift.chart.parameters) :
    (decodedData s w reps D count F).cert.adjointSet = AdjointShape.activeSet (adjointLayout s) := rfl

set_option maxHeartbeats 800000 in
/-- Recover the adjoint shape predicate on the data carrying the existing cell
and shape facts, with the azimuthal order from the same decoder. -/
theorem isAdjointShapeEntry_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.rowShift.shift.chart.parameters) :
    IsAdjointShapeEntry (decodedData s w.val reps D count F) (decodeAdjoint s w.val) := by
  let base := ShapeCandidate.decodedData s.base (baseData s w.val) reps D count F
  have h := AdjointShape.isAdjointShapeEntry_of_witness regularity (adjointLayout s) (adjointWitness s w) base rfl
  exact ⟨h.params_valid,rfl,h.field_valid,h.highOrder_ge,fun _ _ _ => rfl⟩

set_option maxHeartbeats 800000 in
/-- The fixed constants, row, actuator, shape, profile and shift facts hold
on the same paper data as the decoded adjoint shape condition. -/
theorem adjointCandidate_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.base.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    let d := decodedData s w.val reps D count F
    let b := ShapeCandidate.baseData s.base (baseData s w.val)
    let v := RowActuators.shiftTable s.base b
    let p := ShiftEnclosure.decodeProfile s.base.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.base.rowShift.shift v N
    let cap := RowInstance.weightCap s.base.rowShift (RowActuators.rowData s.base b)
    CellConstants.Holds d cap ∧ d.azimuthOrder = 19 ∧ Instance.IsRowInstance d cap ∧
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (RowActuators.supportLayout s.base) b F)
      (ActuatorSupport.supportRadius (RowActuators.supportLayout s.base) b) ∧
    ShapeValuesFacts d ∧ IsProfileShapeEntry d p ∧ IsAdjointShapeEntry d (decodeAdjoint s w.val) ∧
    ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.base.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin := by
  intro d b v p ν cap
  let A := AdjointShape.withAdjointData (adjointLayout s) (adjointData s w.val) D
  let base := constantsWitness s w
  have constants := CellConstants.cellConstants_of_witness s.base base reps A count F
  obtain ⟨azimuth,rows,actuators,values,profile,shift,coerciveL2,coercivePin⟩ :=
    ShapeCandidate.shapeCandidate_of_witness regularity agree s.base (CellConstants.shapeWitness s.base base)
      reps A count F N
  exact ⟨constants,azimuth,rows,actuators,values,profile,
    isAdjointShapeEntry_of_witness regularity s w reps D count F,shift,coerciveL2,coercivePin⟩

end
end AlpogeBuckmaster.Translation.AdjointCandidate
