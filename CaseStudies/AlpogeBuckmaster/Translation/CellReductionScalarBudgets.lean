import Translation.CellReductionNativeScalars
import Translation.InstanceScalarsDefect

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem Breakdown.CellReduction.Instantiation
open PotentialEntry (read read_pipe)
noncomputable section

/-- Decode the certificate's two defect allowances from the same projected
budget used by the finite energy, row, and defect size tests. -/
def Sources.withScalarBudgets (a : Sources s P)
    (budget : TensorMap [P] [ReductionScalarBudgets.Data s.base]) : Sources s P :=
  {a with defectCaps := budget.pipeMaps (AppendBlock.suffixMap (ReductionScalarBudgets.prefixWidth s.base) 2)}

private theorem budget_caps (s : Layout n width c e m) (a : Sources s P)
    (budget : TensorMap [P] [ReductionScalarBudgets.Data s.base]) (w : Tensor P) :
    read (a.withScalarBudgets budget).defectCaps w =
      AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) (read budget w) :=
  read_pipe budget (AppendBlock.suffixMap (ReductionScalarBudgets.prefixWidth s.base) 2) w

private theorem replay_defect (s : Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    (replayData s a w reps B).cert.defectBound = fun _ => read a.defectCaps w (vecCoord 0) := rfl

private theorem replay_rows (s : Layout n width c e m) (a : Sources s P)
    (w : Tensor P) (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    (replayData s a w reps B).cert.defectRowBound = fun _ => read a.defectCaps w (vecCoord 1) := rfl

/-- Transport a budget with the same scalar prefix and the same two finite caps
to the certificate used by the native replay. -/
theorem scalar_budget_agreement_of_read (s : Layout n width c e m) (a : Sources s P)
    (budget : TensorMap [P] [ReductionScalarBudgets.Data s.base]) (w : Tensor P)
    (v : (InstanceScalars.certificate s).witness)
    (samePrefix : (InstanceScalars.instanceWitness s v).val = a.data w)
    (sameBudget : ReductionScalarBudgets.baseData s.base (read budget w) = InstanceScalars.projectedData s v.val)
    (sameCaps : read a.defectCaps w = AppendBlock.blockData (ReductionScalarBudgets.prefixWidth s.base) (read budget w))
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    let seed := decodedData s a w reps B.offset
    let count := mesh_count s a w reps B.offset
    InstanceScalars.DefectBudgetAgreement s v reps seed count B (read budget w) := by
  intro seed count
  have replay := scalar_replay_eq s a w v samePrefix reps B
  refine ⟨sameBudget, fun q _ => ?_, fun q _ => ?_⟩
  · rw [replay, replay_defect, sameCaps]
  · rw [replay, replay_rows, sameCaps]

/-- A budget projection sharing the original scalar prefix supplies the exact
defect and row allowances of the native data. -/
theorem scalar_budget_agreement (s : Layout n width c e m) (a : Sources s P)
    (budget : TensorMap [P] [ReductionScalarBudgets.Data s.base]) (w : Tensor P)
    (v : (InstanceScalars.certificate s).witness)
    (samePrefix : (InstanceScalars.instanceWitness s v).val = a.data w)
    (sameBudget : ReductionScalarBudgets.baseData s.base (read budget w) = InstanceScalars.projectedData s v.val)
    (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (parameters s)) :
    let source := a.withScalarBudgets budget
    let seed := decodedData s source w reps B.offset
    let count := mesh_count s source w reps B.offset
    InstanceScalars.DefectBudgetAgreement s v reps seed count B (read budget w) := by
  intro source seed count
  exact scalar_budget_agreement_of_read s source budget w v samePrefix sameBudget
    (budget_caps s a budget w) reps B

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
