import Translation.AssemblyRowFunctionalNativeActuatorProgram
import Translation.InstanceDataReductionNativeReplay
import Translation.InstanceDataReductionEvalArgs

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode
open Breakdown.CertCell Breakdown.CellLayerSystem
open InstanceData.Reduction
open private polynomialInput_read from Translation.InstanceDataReductionEvalArgs

noncomputable section

theorem reductionModelData (r : Layout n width c e m) (a : Native.Sources r P) (w : Tensor P) :
    read (a.reduction.pipeMaps (polynomialInput r)) w = polynomialData r (a.data w) :=
  (PotentialEntry.read_pipe a.reduction (polynomialInput r) w).trans (polynomialInput_read r (a.data w))

theorem reductionActuatorModelLabels (r : Layout n width c e m) (a : Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (K : Fin n) (i : Fin (parameters r)) :
    let D := Native.replayData r a w reps B
    (D.actuatorValues i).labels K = InstanceModel.labels (a.actuator.layouts i) K .velocity := rfl

theorem reductionActuatorModelCoefficient (r : Layout n width c e m) (a : Native.Sources r P) (w : Tensor P)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters r))
    (K : Fin n) (i : Fin (parameters r)) (ι : ℤ × ℤ) (j : Fin 3) :
    let D := Native.replayData r a w reps B
    (D.actuatorValues i).comp K ι j =
      InstanceModel.polynomial (a.actuator.layouts i) (a.actuator.data w i) K .velocity ι j.val := rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
