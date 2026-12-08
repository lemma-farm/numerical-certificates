import Translation.AssemblyRowFunctionalNativeBudgetStatic
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.AssemblyRowFunctionalNativeOwn
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell
open AssemblyRows AssemblyCellBlocks AssemblyCellBlocks.Packed
noncomputable section

attribute [local irreducible] entries decodeAssembly cellActuatorModel
  staticRowBudgetOperands packedBudgetOperands

set_option maxHeartbeats 650000 in
/-- The fixed budget operand maps read the same values as the decoded assembly. -/
theorem InputLayout.nativeBudgetOperands_match
    {n width c e m : ℕ} {P : TensorTy}
    (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
    (w : Tensor P) :
    let l := a.cells.forReduction s a.reduction
    let model := rowModelInput s a
    let B := entries s a v.shells v.offset w
    let D := replayData s a w v.reps B
    let same := cellMesh s a w v.reps B
    let L := v.cellPlan.axes l w D same
    let D₁ := l.withCharges w D same
    let R := l.decodeWithPins w D same
    let A := decodeAssembly (D := D₁) (R := R) L
      (v.assembly.blockTables l w D same) (cellActuatorModel D₁)
    let Q := AssemblyCouplingPacked.decode (D := D₁) (R := R) («L» := L)
      (v.assembly.couplingLayout l w D same) w
    (staticRowBudgetOperands l v.assembly s.model model rowPiMap).Matches w A Q := by
  intro l model B D same L D₁ R A Q
  have modelEval (K : Fin D.mesh.count) :
      D.modelErrors K = InstanceModel.errors s.model (TreeCandidate.Program.read model w)
        (K.cast (congrArg CellMesh.count same).symm) := by
    change D.modelErrors K = InstanceModel.errors s.model (PotentialEntry.read model w) K
    rw [show PotentialEntry.read model w = polynomialData s (a.data w) from rowModelInput_at s a w]
    rfl
  let agrees (o : RowBudgetOperands P D₁.mesh.count) : Prop :=
    RowBudgetOperands.Matches (D := D₁) (R := R) o w A Q
  let fixed := staticRowBudgetOperands l v.assembly s.model model rowPiMap
  let decoded := packedBudgetOperands l w D same v.assembly s.model model rowPiMap
  have operands := staticRowBudgetOperands_eq l v.assembly s.model model rowPiMap w D same
  have countEq : congrArg CellMesh.count same = (rfl : n = n) := Subsingleton.elim _ _
  rw [countEq] at operands
  have equal : fixed = decoded := operands
  have packed : agrees decoded :=
    packedBudgetOperands_matches l w D same v.assembly s.model model rowPiMap
      modelEval (rowPiMap_eval w) (cellActuatorModel D₁)
  exact Eq.mp (congrArg agrees equal.symm) packed

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
