import Translation.InstanceDataComplete
import Translation.InstanceDataModelShared

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates Breakdown.CertCell
open Breakdown.CertCell.CellCalculus (IsPeriodModel)
noncomputable section

private theorem withModel_preserves_instance (s : InstanceModel.Layout n) (w : Tensor (InstanceModel.Data s))
    (D : CellLayerData k C nE nM) (count : D.mesh.count = n)
    (X : Instance.InstanceData k C nE nM) (h : Instance.IsInstanceEntry D X) :
    Instance.IsInstanceEntry (InstanceModel.withModel s w D count) X := by
  exact ⟨⟨h.rows.values,h.rows.rowField_eq,h.rows.rowWeight_eq,h.rows.coercivity_pos,
      h.rows.rowBound_nonneg,h.rows.rowBound_ge⟩,
    ⟨h.weights.values,h.weights.flip,h.weights.pieces_eq,h.weights.c_eq,h.weights.eps_frame_flip,
      h.weights.mu_frame_flip,h.weights.eps_speed_flip,h.weights.mu_speed_flip⟩,
    ⟨h.actuators.azimuth_pos,h.actuators.modes_bound,h.actuators.eps_avoid,h.actuators.mu_avoid⟩,
    ⟨h.pins.mesh_valid,h.pins.pin_eq,h.pins.closed⟩,h.symmetries⟩

/-- The finite model can be installed on the checked instance when both
projections use the same cell tensor. The period test then concerns that
instance's actual projected parameter domain. -/
private theorem instance_with_model (s : ModelCandidate.Layout n)
    (t : WeightTableLayout width c s.base.rowShift.shift.chart.parameters nE nM) (jmax : ℕ)
    (forms : WeightEnclosure.ShapeLayout t.weights)
    (pins : InstanceDataPins.Layout (ShapeCandidate.Data s.base) s.base.rowShift.shift.chart.parameters n)
    (w : (fullCertificate s.base t forms (coupledModes s.base t jmax) pins).witness)
    (model : (ModelCandidate.certificate s).witness)
    (same : ModelCandidate.cellData s model.val = coupledCell s.base w.val)
    (D : CellLayerData s.base.rowShift.shift.chart.parameters (Fin c) nE nM) (count : D.mesh.count = n)
    (reps : Finset (ℤ × ℤ)) :
    let x := coupledInstance s.base t jmax w.val
    let cell := coupledCell s.base w.val
    let A := instanceAmbient s.base cell D count pins x
    let d := ModelCandidate.decodedData s model.val reps A rfl
    let X := GivenCandidate.instanceData s.base cell x
    Instance.IsInstanceEntry d X ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder ∧
      InstanceModel.ModelFacts d ∧
      ∀ K, IsPeriodModel d.cert.params d.cert.period d.model.periodInverse (d.modelErrors K).periodInverse := by
  intro x cell A d X
  have hi := instance_of_full_witness s.base t forms pins jmax w D count reps
  have models : InstanceModel.ModelFacts d := ModelCandidate.model_facts s model.val reps A rfl
  have period : ∀ K, IsPeriodModel d.cert.params d.cert.period d.model.periodInverse (d.modelErrors K).periodInverse :=
    ModelCandidate.period_model s model reps A rfl
  let given := GivenCandidate.decodedData s.base cell reps A rfl
  let augmented := InstanceModel.withModel s.model (ModelCandidate.modelData s model.val) given rfl
  have e : d = augmented := congrArg (fun v : Tensor (ShapeCandidate.Data s.base) =>
    InstanceModel.withModel s.model (ModelCandidate.modelData s model.val)
      (GivenCandidate.decodedData s.base v reps A rfl) rfl) same
  have h : Instance.IsInstanceEntry augmented X :=
    withModel_preserves_instance s.model (ModelCandidate.modelData s model.val) given rfl X hi.1
  refine ⟨e.symm ▸ h, ?_, models, period⟩
  exact e.symm ▸ hi.2

/-- One witness supplies the full instance and the model period test. The
two decoders share the original cell coordinates, including every pin input. -/
theorem instance_of_model_witness (s : ModelCandidate.Layout n)
    (t : WeightTableLayout width c s.base.rowShift.shift.chart.parameters nE nM) (jmax : ℕ)
    (forms : WeightEnclosure.ShapeLayout t.weights)
    (pins : InstanceDataPins.Layout (ShapeCandidate.Data s.base) s.base.rowShift.shift.chart.parameters n)
    (w : (ModelLink.certificate s t forms (coupledModes s.base t jmax) pins).witness)
    (D : CellLayerData s.base.rowShift.shift.chart.parameters (Fin c) nE nM) (count : D.mesh.count = n)
    (reps : Finset (ℤ × ℤ)) :
    let v := ModelLink.instanceData s w.val
    let x := coupledInstance s.base t jmax v
    let cell := coupledCell s.base v
    let A := instanceAmbient s.base cell D count pins x
    let d := ModelCandidate.decodedData s (ModelLink.modelData s w.val) reps A rfl
    let X := GivenCandidate.instanceData s.base cell x
    Instance.IsInstanceEntry d X ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder ∧
      InstanceModel.ModelFacts d ∧
      ∀ K, IsPeriodModel d.cert.params d.cert.period d.model.periodInverse (d.modelErrors K).periodInverse :=
  instance_with_model s t jmax forms pins
    (ModelLink.instanceWitness s t forms (coupledModes s.base t jmax) pins w)
    (ModelLink.modelWitness s t forms (coupledModes s.base t jmax) pins w)
    (ModelLink.cellData_eq s w.val) D count reps

end
end AlpogeBuckmaster.Translation.InstanceData
