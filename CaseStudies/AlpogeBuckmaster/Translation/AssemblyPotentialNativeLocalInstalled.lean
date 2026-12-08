import Translation.AssemblyPotentialNativeLocalMatches
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.InstanceDataReductionNativeInputs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Assembly CellCalculus
open CellCalculusRecord
open AssemblyPotential AssemblyPotential.Packed
open TreeCandidate.Program (read)
open private reductionRowWitness_val from Translation.CellCalculusRecordReduction
noncomputable section
set_option hygiene false

variable {n width c e m : ℕ}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "model" => rowModelInput s a
local notation "O" => staticLocalOperands l v.assembly s.model model

variable (w : Tensor P)
local notation "B" => entries s a v.shells v.offset w
local notation "D" => replayData s a w v.reps (B)
local notation "same" => cellMesh s a w v.reps (B)
local notation "J" => fun K : Fin (D).mesh.count => (Fin.cast (Eq.symm (congrArg CellMesh.count (same))) K : Fin n)
local notation "actuator" => AssemblyRows.cellActuatorModel ((l).withCharges w (D) (same))

local notation "L" => v.cellPlan.axes l w D same
local notation "A" => AssemblyCellBlocks.decodeAssembly L (v.assembly.blockTables l w D same) actuator
local notation "Q" => AssemblyCouplingPacked.decode (v.assembly.couplingLayout l w D same) w

attribute [local irreducible] Reduction.certificate in
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1400000 in
theorem InputLayout.potentialOperands_match
    (reduction : (Reduction.certificate s).witness) (reductionAt : reduction.val = a.data w) :
    LocalOperands.Matches («D» := (l).withCharges w (D) (same))
      (R := (l).decodeWithPins w (D) (same)) O w A Q J := by
  let row := reductionRowWitness s reduction
  have rowAt : row.val = (l).toLayout.rowData w :=
    (reductionRowWitness_val s reduction).trans ((reductionRowView_eval s reduction.val).symm.trans
      ((congrArg (PotentialEntry.read (reductionRowView s)) reductionAt).trans
        (a.cells.reductionRows s a.reduction w).symm))
  have modelAt (K : Fin (D).mesh.count) :
      (D).modelErrors K = InstanceModel.errors s.model (read model w) (J K) := by
    change (D).modelErrors K = InstanceModel.errors s.model (PotentialEntry.read model w) K
    rw [rowModelInput_at]
    rfl
  exact staticLocalOperands_matches l v.assembly w (D) (same) s.model model modelAt
    row rowAt actuator

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
