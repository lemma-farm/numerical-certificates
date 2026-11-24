import Translation.AssemblyRowFunctionalNativeBudgetStrictReplay
import Translation.AssemblyRowFunctionalNativeBudgetOperandsReplay

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Assembly CellCalculus Breakdown.CellCert.CellAnalysis
open AssemblyRows AssemblyRows.NativeProgram AssemblyGamma.NativeCertificate
open AssemblyCellBlocks AssemblyCellBlocks.Packed
open private rowBudgetChecks_of_schedule from Translation.AssemblyRowFunctionalNativeBudgetStrictReplay
noncomputable section
set_option hygiene false
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs
set_option maxHeartbeats 2600000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "l" => a.cells.forReduction s a.reduction
local notation "model" => rowModelInput s a
local notation "degree" => staticCrossDegree s

variable (w : (staticRowBudgetCertificate l v.assembly s.model model rowPiMap degree).witness)
local notation "I" => v.inputs s a w.val
local notation "B" => entries s a v.shells v.offset w.val
local notation "D₀" => replayData s a w.val v.reps B
local notation "same" => cellMesh s a w.val v.reps B
local notation "L" => v.cellPlan.axes l w.val D₀ same
local notation "D₁" => (l).withCharges w.val D₀ same
local notation "R₁" => (l).decodeWithPins w.val D₀ same
local notation "A" => decodeAssembly (D := D₁) (R := R₁) L
  (v.assembly.blockTables l w.val D₀ same) (cellActuatorModel D₁)
local notation "Q" => AssemblyCouplingPacked.decode (D := D₁) (R := R₁) («L» := L)
  (v.assembly.couplingLayout l w.val D₀ same) w.val

/-- Replay the fixed budget tests directly on the common assembly and model projections. -/
theorem InputLayout.rowBudgetChecks_of_native (mesh : IsCellMesh (I).D.mesh) :
    NativeRowBudgetChecks (D := D₁) (R := R₁) A Q :=
  rowBudgetChecks_of_schedule s a v w (v.nativeBudgetOperands_match s a w.val) mesh

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
