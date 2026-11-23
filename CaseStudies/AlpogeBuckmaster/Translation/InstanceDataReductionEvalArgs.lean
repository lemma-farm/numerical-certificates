import Certificate.InstanceDataReductionEval
import Translation.InstanceDataReductionMesh

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction
open NumericalCertificates RealNode
open private one from Translation.AppendBlock
open private dataMap from Certificate.AppendBlock
noncomputable section

private theorem potentialInput_read (s : Layout n width c nE nM) (w : Tensor (Data s)) :
    PotentialEntry.read (potentialInput s) w = potentialData s w := by
  dsimp only [potentialInput]
  erw [PotentialEntry.read_pipe, PotentialEntry.read_pipe]
  rfl

private theorem polynomialInput_read (s : Layout n width c nE nM) (w : Tensor (Data s)) :
    PotentialEntry.read (polynomialInput s) w = polynomialData s w := by
  dsimp only [polynomialInput]
  erw [PotentialEntry.read_pipe, PotentialEntry.read_pipe]
  rfl

private theorem wallInput_read (s : Layout n width c nE nM) (w : Tensor (Data s)) :
    PotentialEntry.read (wallInput s) w = wallData s w := by
  unfold wallInput
  rw [PotentialEntry.read_pipe, potentialInput_read]
  rfl

set_option maxHeartbeats 350000 in
/-- Select exactly the original model and wall entries, keeping the time and
point queries. -/
theorem modelEvalArgs_eval (s : Layout n width c nE nM) (w : Tensor (Data s)) (σ : Tensor R0)
    (y : Tensor (Vec 3)) :
    (modelEvalArgs s).eval (.cons w (.cons σ (.cons y .nil))) =
      .cons (polynomialData s w) (.cons (wallData s w) (.cons σ (.cons y .nil))) := by
  simp only [modelEvalArgs, TensorMap.pairMaps_eval, dataMap, TensorMap.pipeMaps_eval]
  change ((polynomialInput s).eval (.cons w .nil)).append
    (((wallInput s).eval (.cons w .nil)).append (.cons σ (.cons y .nil))) = _
  rw [one ((polynomialInput s).eval _), one ((wallInput s).eval _)]
  change Tuple.cons (PotentialEntry.read (polynomialInput s) w)
    (.cons (PotentialEntry.read (wallInput s) w) (.cons σ (.cons y .nil))) = _
  exact congrArg₂ (fun model walls => Tuple.cons model (.cons walls (.cons σ (.cons y .nil))))
    (polynomialInput_read s w) (wallInput_read s w)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction
