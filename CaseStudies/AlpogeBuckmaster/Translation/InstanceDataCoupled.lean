import Translation.InstanceDataCoupling
import Translation.InstanceDataGivenPins
import Translation.InstanceDataWeightTables

namespace AlpogeBuckmaster.Translation.InstanceData
open NumericalCertificates Breakdown.CertCell WeightEnclosure
open RowActuators (Layout)
noncomputable section

def coupledModes (s : Layout n) (t : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM)
    (jmax : ℕ) : ModeLayout s.rowShift.shift.chart.parameters nE nM :=
  candidateModes s jmax (fun i => (t.weights.eps i).modes) (fun i => (t.weights.mu i).modes)

def coupledInstance (s : Layout n) (t : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM)
    (jmax : ℕ) (w : Tensor (CoupledData s width)) :
    Instance.InstanceData s.rowShift.shift.chart.parameters (Fin c) nE nM :=
  let cap := RowInstance.weightCap s.rowShift (RowActuators.rowData s (ShapeCandidate.baseData s (coupledCell s w)))
  tableInstance t (coupledWeights s w) cap (coupledModes s t jmax).actuators jmax

/-- The decoded model, given field and scalar inputs remain in the ambient
instance. The checks use these same pin tables, mode catalogs and weights. -/
theorem instance_of_coupled_witness (s : Layout n)
    (t : WeightTableLayout width c s.rowShift.shift.chart.parameters nE nM) (jmax : ℕ)
    (pins : InstanceDataPins.Layout (ShapeCandidate.Data s) s.rowShift.shift.chart.parameters n)
    (w : (coupledCertificate s t (coupledModes s t jmax) pins).witness)
    (D : CellLayerData s.rowShift.shift.chart.parameters (Fin c) nE nM) (count : D.mesh.count = n)
    (reps : Finset (ℤ × ℤ)) (values : Instance.IsWeightValues (decodeWeights t.weights (coupledWeights s w.val))) :
    let x := coupledInstance s t jmax w.val
    let cell := coupledCell s w.val
    let A := instanceAmbient s cell D count pins x
    let d := GivenCandidate.decodedData s cell reps A rfl
    let X := GivenCandidate.instanceData s cell x
    Instance.IsInstanceEntry d X ∧ Bridge.IsModeClass d.cert.symmetries d.azimuthOrder := by
  intro x cell A d X
  let ww := coupledWeightWitness s t (coupledModes s t jmax) pins w
  obtain ⟨flip,ef,mf,es,ms⟩ := tableReflections t ww x.rowWeightMax x.actuatorModes jmax
  exact instance_on_given s D count x (fun i => (t.weights.eps i).modes) (fun i => (t.weights.mu i).modes)
    (coupledCellWitness s t (coupledModes s t jmax) pins w) pins
    (coupledPinWitness s t (coupledModes s t jmax) pins w) rfl reps
    (decodeWeights_eps_modes t.weights _) (decodeWeights_mu_modes t.weights _) values flip
    (weightCoercivity t ww) (coupled_cMu s t (coupledModes s t jmax) pins w) ef mf es ms

end
end AlpogeBuckmaster.Translation.InstanceData
