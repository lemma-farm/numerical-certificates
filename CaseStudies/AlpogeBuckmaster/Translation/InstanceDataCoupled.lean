import Translation.InstanceDataCoupling
import Translation.InstanceDataGiven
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

end
end AlpogeBuckmaster.Translation.InstanceData
