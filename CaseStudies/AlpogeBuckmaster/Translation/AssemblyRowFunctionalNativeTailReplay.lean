import Translation.AssemblyRowFunctionalNativeRegions
import Translation.AssemblyRowFunctionalNativeProjectionProgramRegionSound

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell Assembly
open AssemblyRows AssemblyRows.NativeBand AssemblyCellBlocks AssemblyCellBlocks.Packed
open AssemblyRows.ProjectionProgram
open TreeCandidate.Program (read)
noncomputable section
set_option hygiene false
set_option maxHeartbeats 3200000
set_option maxRecDepth 2400
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.inputs CoverViews.rawEntries
  decodeAssembly decodeBlocks CellPlan.axes CellPlan.cell CellCalculusRecord.FiniteLayout.withCharges
attribute [local irreducible] rowCrossTest

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)
local notation "l" => CellCalculusRecord.FiniteLayout.forReduction s a.reduction a.cells

section

variable (w : Tensor P)
local notation "I" => v.inputs s a w
local notation "b" => entries s a v.shells v.offset w
local notation "D" => replayData s a w v.reps b
local notation "same" => cellMesh s a w v.reps b
local notation "Q" => (l).withCharges w D same
local notation "A" => decodeAssembly (v.cellPlan.axes l w D same) (v.assembly.blockTables l w D same)
  (cellActuatorModel Q)

set_option maxHeartbeats 800000 in
private theorem packedRowCross_eq
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (label : ℤ × ℤ) (p : ℝ × ℝ) (j : Fin 12) :
    rowCrossTest (I).D K ((I).Y.assembly.blocks K) i label p j =
      rowCrossTest Q K ((A).blocks K) i label p j := by
  unfold rowCrossTest rowTestPoly
  rfl

private theorem nativeTailCross_at
    (mesh : IsCellMesh (I).D.mesh)
    (bounds : CrossDegreeBounds (I).Y.assembly (staticCrossDegree s))
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (ι : (I).D.mesh.resolved K)
    (j : Fin 12) (p : ℝ × ℝ) (hp : p ∈ ((I).D.mesh.box K).rect) :
    (referenceTablePoly (staticCrossDegree s K + staticCrossDegree s K)
      (read (v.crossColumnMap s a (staticCrossDegree s) K i ι.val j) w)).eval ((I).D.mesh.box K) p =
      rowCrossTest Q K ((A).blocks K) i ι.val p j := by
  have included := Finset.mem_union_right ((I).D.mesh.band K) ι.property
  have coeff := v.crossColumnMap_at s a (staticCrossDegree s) w bounds K i ι.val included
    j (v.rowCodeLabel_eq s a w K i) (v.rowCodeTest_eq s a w K i)
  let eval (x : AssemblyElimination.Coeff (staticCrossDegree s K + staticCrossDegree s K)) :=
    AssemblyElimination.eval ((I).D.mesh.box K) x p
  exact (congrArg eval coeff).trans
    ((rowCrossCoefficients_eval bounds mesh K i ι.val included p hp j).trans
      (packedRowCross_eq s a v w K i ι.val p j))

end

attribute [local irreducible] BulkTailMatches InputLayout.rowTailRegions TreeCandidate.Program.certificate
  referenceTablePoly InputLayout.crossColumnMap TreeCandidate.Program.read staticCrossDegree
set_option allowUnsafeReducibility true in
attribute [local reducible] InputLayout.rowTailMode InputLayout.nativeRowTailCross

variable (views : RowProjectionViews v.cellPlan P) (covered : v.RowTailModes s a)
variable (check : (TreeCandidate.Program.certificate (v.rowTailRegions s a views covered (v.nativeRowTailCross s a))).witness)
local notation "w" => check.val
local notation "b" => entries s a v.shells v.offset w
local notation "D₀" => replayData s a w v.reps b
local notation "same" => cellMesh s a w v.reps b
local notation "L" => CellPlan.axes l w D₀ same v.cellPlan
local notation "W" => CellPlan.Inputs.blockTables l w D₀ same v.assembly
local notation "Q" => (l).withCharges w D₀ same
local notation "R₀" => (l).decodeWithPins w D₀ same

set_option maxHeartbeats 1200000 in
theorem InputLayout.bulkTailChecks_of_native
    (row : (RowShift.certificate shift).witness)
    (rowEq : row.val = (l).toLayout.rowData w)
    (mesh : IsCellMesh (D₀).mesh) :
    BulkTailMatches (D := Q) (R := R₀) L W (cellActuatorModel Q) :=
  let A := decodeAssembly (D := Q) (R := R₀) L W (cellActuatorModel Q)
  let bounds : CrossDegreeBounds A (staticCrossDegree s) :=
    v.staticCrossBounds_onNativeLayer s a w (R := R₀) A
  v.bulkTailMatches_of_static s a views covered
    (degree := fun K => staticCrossDegree s K + staticCrossDegree s K)
    (v.nativeRowTailCross s a) check (D := D₀) same
    row rowEq mesh (crossDegree := staticCrossDegree s) bounds
    (fun K i ι j p hp => by
      change Fin n at K
      change Fin (v.cellPlan.rows K) at i
      have checked := nativeTailCross_at s a v w mesh (v.staticCrossBounds s a w) K i ι j p hp
      refine Eq.trans ?_ (checked.trans ?_)
      · rfl
      · rfl)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
