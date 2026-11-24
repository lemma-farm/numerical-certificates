import Translation.OffsetEnclosureReduction
import Translation.OffsetEnclosureDefect
import Translation.OffsetEnclosureActuators

namespace AlpogeBuckmaster.Translation.ReductionOffset
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
open Breakdown.CellReduction.Instantiation
open PotentialEntry (read read_pipe)
open private reductionView_read from Translation.OffsetEnclosureReduction
noncomputable section

theorem coefficientBase_eq (s : ReductionAdjoint.Layout n) (m : ℕ) (w : Tensor (Data s m)) :
    OffsetEnclosure.baseData s.base.base m (OffsetEnclosure.extensionData s.base.base m (reductionView s) w) =
      ReductionAdjoint.reductionData s (baseData s m w) := by
  rw [OffsetEnclosure.extensionData_base]
  exact reductionView_read s (baseData s m w)

private theorem actuatorTable_eq (s : InstantiationCandidate.Layout n) (w : Tensor (ReductionCandidate.Data s)) :
    OffsetEnclosure.actuatorTable s w = LinkedPotentials.rowCandidate s w := by
  simp only [OffsetEnclosure.actuatorTable, OffsetEnclosure.shapePrefix, read_pipe]
  change read (ShapeCandidate.baseInput s.base.base)
    (read (AdjointCandidate.baseInput s.base) (OffsetEnclosure.adjointPrefix s w)) = _
  rw [OffsetEnclosure.adjointPrefix_eq]
  rfl

set_option maxHeartbeats 1000000 in
/-- Exact finite views used by the offset evaluator on the already decoded reduction layer. -/
theorem decodedFields (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM)
    (cells : D.mesh.count = n) (B : ReductionEntries (count s)) :
    let d := ReductionAdjoint.decodedData s w reps D cells B
    let c := s.base.base
    let b := ReductionAdjoint.reductionData s w
    (∀ j ∈ d.cert.adjointSet, (OffsetEnclosure.shiftLayout c).adjoint j = true) ∧
    (∀ i j, d.cert.frame i j = OffsetEnclosure.sampledFrame c b (pairCoord i j)) ∧
    d.cert.params = OffsetEnclosure.defectDomain c b ∧
    d.cert.actuator = OffsetEnclosure.actuatorModel c b := by
  intro d c b
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    exact (Finset.mem_filter.mp (show j ∈ ShiftEnclosure.adjoints (OffsetEnclosure.shiftLayout c) from hj)).2
  · intro i j
    unfold OffsetEnclosure.sampledFrame
    rw [OffsetEnclosure.shiftInput_read]
    rfl
  · rw [OffsetEnclosure.defectDomain_eq_parameters c b D.cert]
    dsimp only [d, ReductionAdjoint.decodedData, FrozenEnclosureCandidate.decodedData,
      LinkedPotentials.decodedData, ReductionCandidate.decodedData, ReferenceInstantiation.dataWithPressure,
      InstantiationCandidate.dataWithPressure, AdjointCandidate.decodedData, ShapeCandidate.decodedData,
      RowActuators.partialData, ShiftEnclosure.withProfileData, ShiftEnclosure.withShiftData,
      ShiftEnclosure.withParameters, AdjointLinks.withLinksData, Offset.withOffsetData,
      ExtendedCertificateData.params]
    rfl
  · have h := OffsetEnclosure.actuatorModel_eq c b D (ReferenceInstantiation.shape c (ReductionCandidate.reference c b))
    rw [actuatorTable_eq] at h
    dsimp only [d, ReductionAdjoint.decodedData, FrozenEnclosureCandidate.decodedData,
      LinkedPotentials.decodedData, ReductionCandidate.decodedData, ReferenceInstantiation.dataWithPressure,
      InstantiationCandidate.dataWithPressure, AdjointCandidate.decodedData, ShapeCandidate.decodedData,
      RowActuators.partialData, ShiftEnclosure.withProfileData, ShiftEnclosure.withShiftData,
      ShiftEnclosure.withParameters, ShiftEnclosure.withCoercivityData, AdjointLinks.withLinksData,
      Offset.withOffsetData]
    exact h.symm

private theorem links_offset (D : CellLayerData k C nE nM) (c : Tensor (AdjointLinks.Coefficients k))
    (O : OffsetExpansionEntry k) :
    let d := AdjointLinks.withLinksData D c O
    {d with cert := Offset.withOffsetData d.cert O} = d := by
  cases D
  dsimp only [AdjointLinks.withLinksData, Offset.withOffsetData, Offset.sumArguments]

set_option maxHeartbeats 1000000 in
theorem decodedData_offset (s : ReductionAdjoint.Layout n) (w : Tensor (ReductionAdjoint.Data s))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (count s) C nE nM)
    (cells : D.mesh.count = n) (B : ReductionEntries (count s)) :
    let d := ReductionAdjoint.decodedData s w reps D cells B
    {d with cert := Offset.withOffsetData d.cert (ReductionAdjoint.reduction s w B).offset} = d := by
  dsimp only [ReductionAdjoint.decodedData, ReductionAdjoint.reduction, FrozenEnclosureCandidate.decodedData,
    FrozenEnclosureCandidate.reduction, LinkedPotentials.decodedData, LinkedPotentials.reduction,
    ReductionCandidate.decodedData]
  exact links_offset _ _ _

end
end AlpogeBuckmaster.Translation.ReductionOffset
