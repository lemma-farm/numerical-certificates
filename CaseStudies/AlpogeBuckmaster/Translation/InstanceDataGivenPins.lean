import Translation.InstanceDataGiven
import Translation.InstanceDataPins

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates Breakdown Breakdown.CertCell
open RowActuators (Layout)
open ShapeCandidate (Data)
noncomputable section

/-- Decode the pins on the row mesh before constructing the profile's pin
pairings. The pin coefficients and physical boxes then both survive the
given-field decoder. -/
def pinAmbient (s : Layout n) (w : Tensor (Data s)) (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n)
    (pins : InstanceDataPins.Layout (Data s) s.rowShift.shift.chart.parameters n) :
    CellLayerData s.rowShift.shift.chart.parameters C nE nM :=
  let rows := RowInstance.withRowData s.rowShift (RowActuators.rowData s (ShapeCandidate.baseData s w))
    D count
  InstanceDataPins.withPins pins w rows rfl

set_option maxHeartbeats 800000 in
theorem pins_on_given (s : Layout n) (w : (CellConstants.certificate s).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (pins : InstanceDataPins.Layout (Data s) s.rowShift.shift.chart.parameters n)
    (checkedPins : (InstanceDataPins.certificate pins).witness) (same : checkedPins.val = w.val)
    (reps : Finset (ℤ × ℤ)) :
    Instance.IsPinInstance (GivenCandidate.decodedData s w.val reps (pinAmbient s w.val D count pins) rfl) := by
  let row := RowInstance.withRowData s.rowShift (RowActuators.rowData s (ShapeCandidate.baseData s w.val)) D count
  let rowWitness := RowActuators.rowInstanceWitness s
    (ShapeCandidate.baseWitness s (CellConstants.shapeWitness s w))
  have valid : IsCellMesh row.mesh :=
    (RowInstance.isRowInstance_of_witness s.rowShift rowWitness D count).values.mesh_valid
  refine ⟨?_,?_,?_⟩
  · change IsCellMesh row.mesh
    exact valid
  · rfl
  · intro i
    change (PotentialEntry.decodePinCells (pins i) w.val).IsConjugateClosed row.mesh.box
    rw [← same]
    exact InstanceDataPins.conjugateClosed_of_witness pins checkedPins row.mesh.box i

/-- The ambient instance must already carry the decoded rows before the
pin-dependent target and the mode-class generators are installed. -/
def instanceAmbient (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (pins : InstanceDataPins.Layout (Data s) s.rowShift.shift.chart.parameters n)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) :
    CellLayerData s.rowShift.shift.chart.parameters C nE nM :=
  install (pinAmbient s w D count pins) X

private theorem install_eq (D : CellLayerData k C nE nM)
    (X : Instance.InstanceData k C nE nM)
    (pieces : D.pieces = fun q =>
      X.weights.pieces (X.epsFrame q) (X.muFrame q) X.epsSpeed X.muSpeed)
    (symmetries : D.cert.symmetries = modeSymmetries D.azimuthOrder) : install D X = D := by
  unfold install
  rw [← pieces]
  change {D with cert := {D.cert with symmetries := modeSymmetries D.azimuthOrder}} = D
  rw [← symmetries]

set_option maxHeartbeats 1000000 in
/-- Assemble the paper instance on the same decoded data as the given-field
entry. The row, model-independent pin and actuator checks all use the cell
tensor whose profile target is computed from these pins. -/
theorem instance_on_given (s : Layout n)
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n) (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM)
    (eps : Fin nE → Finset (ℤ × ℤ)) (mu : Fin nM → Finset (ℤ × ℤ))
    (w : (certificate s (candidateModes s X.actuatorRange eps mu)).witness)
    (pins : InstanceDataPins.Layout (Data s) s.rowShift.shift.chart.parameters n)
    (checkedPins : (InstanceDataPins.certificate pins).witness) (same : checkedPins.val = w.val)
    (reps : Finset (ℤ × ℤ))
    (heps : ∀ i, (X.weights.eps i).modes = ↑(eps i))
    (hmu : ∀ i, (X.weights.mu i).modes = ↑(mu i))
    (values : Instance.IsWeightValues X.weights)
    (flip : Instance.IsFlipClosedValues X.weights X.epsMirror X.muMirror)
    (coercivity : X.weights.c = 3 / 50)
    (modeCoercivity : X.weights.cμ =
      ShiftEnclosure.packedEntry (RowActuators.shiftTable s (ShapeCandidate.baseData s w.val)) 0
        ScalarField.cMu.column)
    (epsFrame : ∀ q β, X.epsFrame q (X.epsMirror β) = -X.epsFrame q β)
    (muFrame : ∀ q β, X.muFrame q (X.muMirror β) = -X.muFrame q β)
    (epsSpeed : ∀ β y, X.epsSpeed (X.epsMirror β) (flipPoint y) = X.epsSpeed β y)
    (muSpeed : ∀ β y, X.muSpeed (X.muMirror β) (flipPoint y) = X.muSpeed β y) :
    let A := instanceAmbient s w.val D count pins X
    let d := GivenCandidate.decodedData s w.val reps A rfl
    let x := GivenCandidate.instanceData s w.val X
    Instance.IsInstanceEntry d x ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  intro A d x
  let m := candidateModes s X.actuatorRange eps mu
  let c := cellWitness s m w
  let base := ShapeCandidate.baseWitness s (CellConstants.shapeWitness s c)
  let rowW := RowActuators.rowInstanceWitness s base
  have proveRows := RowInstance.isRowInstance_of_witness s.rowShift rowW D count
  have rows : Instance.IsRowInstance d x.rowWeightMax := by
    exact ⟨proveRows.values,proveRows.rowField_eq,proveRows.rowWeight_eq,
      proveRows.coercivity_pos,proveRows.rowBound_nonneg,proveRows.rowBound_ge⟩
  have provePins := pins_on_given s c D count pins checkedPins same reps
  have pin : Instance.IsPinInstance d := ⟨provePins.mesh_valid,provePins.pin_eq,provePins.closed⟩
  let sw := RowShift.shiftWitness s.rowShift (RowInstance.rowShiftWitness s.rowShift rowW)
  have c_eq : d.coercivity = 3 / 50 := ShiftEnclosure.scalar_fixed s.rowShift.shift sw .coercivity 3 50 (by decide)
  have wt := isWeightInstance d x values flip (coercivity.trans c_eq.symm) epsFrame muFrame epsSpeed muSpeed
  have h := isInstanceEntry d x m (candidate_modes_valid s X.actuatorRange eps mu w) rfl
    (candidate_actuatorModes s w.val X eps mu) rfl heps hmu rows pin wt
  have sameData : install d x = d := by
    apply install_eq d x _ rfl
    funext q
    change {X.weights.pieces (X.epsFrame q) (X.muFrame q) X.epsSpeed X.muSpeed with
      cμ := ShiftEnclosure.packedEntry (RowActuators.shiftTable s (ShapeCandidate.baseData s w.val))
        0 ScalarField.cMu.column} = _
    rw [← modeCoercivity]
    rfl
  exact sameData ▸ h

end
end AlpogeBuckmaster.Translation.InstanceData
