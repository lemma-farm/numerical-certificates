import Translation.CellReductionScalarCandidateAE

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation MeasureTheory
open InstanceData.Reduction (Layout parameters)
open private entries_prefix from Translation.InstanceDataReductionNativePacked
open private packedLayerFields packedOffsetInstalled packedEntryFields from
  Translation.InstanceDataReductionNativeOffsetSound
noncomputable section

attribute [local irreducible] ReductionAdjoint.decodedData ReductionAdjoint.reductionData
  OffsetEnclosure.extensionData OffsetEnclosure.baseData
  OffsetEnclosure.profile OffsetEnclosure.withPackedOffset OffsetEnclosure.linkedOffset
  OffsetEnclosure.defectAt OffsetEnclosure.defectProgram
  InstantiationCandidate.decodePressure PotentialEntry.read ReductionEntriesPacked.decode

section
variable {n width c e m : ℕ}
variable (s : Layout n width c e m) (source : Sources s P) (shells : ℕ)
  (offset : TensorMap [P] [Vec (OffsetEnclosure.blockWidth (parameters s) shells)])
  (w : Tensor P) (reps : Finset (ℤ × ℤ))

local notation "B" => InstanceData.Reduction.Native.entries s source shells offset w
local notation "native" => InstanceData.Reduction.Native.decodePacked s source shells offset w reps
local notation "root" => InstanceData.Reduction.root s (source.data w)
local notation "linked" => ReductionAdjoint.reductionData s.base root

set_option maxRecDepth 1400 in
set_option maxHeartbeats 180000 in
/-- The scalar evaluator on the offset witness's original linked prefix agrees
almost everywhere with the weak defect of the full native layer. -/
theorem defectProgram_ae_of_offset
    (checked : (ReductionOffset.checkedPrograms s.base shells).witness)
    (same : checked.val = PotentialEntry.read (entriesLayout s source shells offset).reduction w)
    (agree : OffsetEnclosure.Agrees) (symmetries : OffsetEnclosure.ProfileSymmetries)
    (inst : InstantiationBounded native (B).profile (B).pressure (B).adjointFields)
    (q : Fin (parameters s) → ℝ) (t : ℝ) :
    ∀ᵐ y : Space ∂volume,
      OffsetEnclosure.defectAt s.base.base.base linked (OffsetEnclosure.defectProgram s.base.base.base) q t y =
        (native).cert.defect q t y := by
  let c₀ := s.base.base.base
  let packed := OffsetEnclosure.extensionData c₀ shells (ReductionOffset.reductionView s.base) checked.val
  let b := OffsetEnclosure.baseData c₀ shells packed
  have prefixEq : b = linked := by
    have p := congrArg (ReductionOffset.baseData s.base shells) same
    exact (ReductionOffset.coefficientBase_eq s.base shells checked.val).trans
      (congrArg (ReductionAdjoint.reductionData s.base)
        (p.trans (entries_prefix s source shells offset w)))
  exact ReductionOffset.defect_ae_from_candidate s.base shells checked native B agree symmetries inst
    (packedOffsetInstalled s source shells offset w reps) q t linked prefixEq
    (packedLayerFields s source shells offset w reps checked.val same)
    (packedEntryFields s source shells offset w checked.val same)

end

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
