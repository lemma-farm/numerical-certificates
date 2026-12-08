import Translation.AssemblyRowFunctionalNativeOwn
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.InstanceDataReductionNativeReplay
import Translation.InstanceDataReductionModel

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open TreeCandidate.Program (read read_pipeMaps)
open CellReductionCredit (ScalarMap scalarAt scalarCoord)
open AssemblyRows (rowTimeFrequency rowPiMap)
noncomputable section

private def inversePeriodKernel (m : InstanceModel.Layout n) : TensorMap [InstanceModel.Data m] [R0] :=
  tensorMap [model] =>
    letTensor value : R0 := CellRows.endpoint model 0;
    yieldTensors [value]

private theorem inversePeriodKernel_eval (m : InstanceModel.Layout n)
    (z : Tensor (InstanceModel.Data m)) :
    read (inversePeriodKernel m) z scalarCoord = InstanceModel.inversePeriod m z := by
  unfold TreeCandidate.Program.read inversePeriodKernel InstanceModel.inversePeriod
  rfl

/-- Read the model's installed inverse period from the original reduction prefix. -/
def rowInversePeriodView (s : Reduction.Layout n width c e m) (a : Sources s P) : ScalarMap P :=
  (rowModelInput s a).pipeMaps (inversePeriodKernel s.model)

theorem rowInversePeriodView_eval (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) :
    scalarAt (rowInversePeriodView s a) w = InstanceModel.inversePeriod s.model (polynomialData s (a.data w)) := by
  change read (rowInversePeriodView s a) w scalarCoord = _
  rw [rowInversePeriodView, read_pipeMaps, inversePeriodKernel_eval]
  exact congrArg (InstanceModel.inversePeriod s.model) (rowModelInput_at s a w)

theorem rowInversePeriodView_replay (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    scalarAt (rowInversePeriodView s a) w = (replayData s a w reps B).model.periodInverse := by
  rw [rowInversePeriodView_eval]
  have h := congrArg (fun d : CellLayerData (parameters s) (Fin c) e m => d.model.periodInverse)
    (model_installed s (a.data w) reps (decodedData s a w reps B.offset)
      (mesh_count s a w reps B.offset) B)
  exact h

/-- Both the model inverse and the time address come from the decoded row inputs. -/
def rowFrequencyView (s : Reduction.Layout n width c e m) (a : Sources s P) (time : ℤ) : ScalarMap P :=
  rowTimeFrequency rowPiMap (rowInversePeriodView s a) time

theorem rowFrequencyView_replay (s : Reduction.Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) (time : ℤ) :
    scalarAt (rowFrequencyView s a time) w =
      2 * Real.pi * (time : ℝ) * (replayData s a w reps B).model.periodInverse := by
  simp [rowFrequencyView, rowInversePeriodView_replay s a w reps B]

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
