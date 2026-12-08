import Certificate.ReductionDefectEnergyView
import Translation.ReductionDefectEnergy
import Translation.ReductionStiffOffset

namespace AlpogeBuckmaster.Translation.ReductionDefectEnergy

open NumericalCertificates RealNode Breakdown
open ReductionAdjoint (Layout)
open AdjointDefectEnclosure (sampleArgs)
open private dataMap from Certificate.AppendBlock
open private inputRefs liftRefs from NumericalCertificates.DSL
open private one select_lift select_all from Translation.AppendBlock
noncomputable section

theorem reductionInput_read (s : Layout n) (v : Tensor (ReductionScalarBudgets.Data s)) :
    PotentialEntry.read (reductionInput s) v =
      ReductionAdjoint.reductionData s (ReductionScalars.baseData s (ReductionScalarBudgets.baseData s v)) := by
  simp only [reductionInput, PotentialEntry.read_pipe, ReductionStiffOffset.reductionView_read]
  rfl

/-- The lifted program evaluates at the same parameter, time, and point in
the actual reduction prefix. -/
theorem defectProgram_eval (s : Layout n) (v : Tensor (ReductionScalarBudgets.Data s))
    (q : Fin (parameters s) → ℝ) (σ : ℝ) (y : Space) :
    (defectProgram s).eval (sampleArgs v q σ y) =
      (OffsetEnclosure.defectProgram s.base.base).eval
        (sampleArgs (ReductionAdjoint.reductionData s
          (ReductionScalars.baseData s (ReductionScalarBudgets.baseData s v))) q σ y) := by
  let query := (.cons (fun u => q (u 0)) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))
    : Tuple Tensor [Vec (parameters s),R0,Vec 3])
  simp only [defectProgram, dataMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change (OffsetEnclosure.defectProgram s.base.base).eval
    (((reductionInput s).eval (.cons v .nil)).append
      (selectTensors (.cons v query) (liftRefs _ (inputRefs _)))) = _
  rw [select_lift, select_all, one ((reductionInput s).eval _)]
  change (OffsetEnclosure.defectProgram s.base.base).eval
    (.cons (PotentialEntry.read (reductionInput s) v) query) = _
  rw [reductionInput_read]
  rfl

end
end AlpogeBuckmaster.Translation.ReductionDefectEnergy
