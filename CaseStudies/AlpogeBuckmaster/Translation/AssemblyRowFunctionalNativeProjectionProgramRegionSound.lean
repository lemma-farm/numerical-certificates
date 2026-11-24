import Translation.AssemblyRowFunctionalNativeProjectionProgramRegions
import Translation.AssemblyRowFunctionalNativeProjectionProgramGeometry
import Translation.AssemblyRowFunctionalNativeProjectionProgramRowTail
import Translation.AssemblyActuatorModelData

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates Breakdown.CertCell Assembly
open AssemblyCellBlocks AssemblyCellBlocks.Packed AssemblyRows AssemblyRows.ProjectionProgram
open TreeCandidate.Program (read)
open private fixedMode normalColumn inverseColumn bulkColumn from Translation.AssemblyRowFunctionalNativeProjectionProgramRegions
noncomputable section
set_option hygiene false
set_option maxRecDepth 2200
set_option maxHeartbeats 1200000

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)
local notation "l" => a.cells.forReduction s a.reduction

private theorem resolvedTransport {M N : CellMesh} (same : M = N) (K : Fin N.count) :
    M.resolved (K.cast (congrArg CellMesh.count same).symm) = N.resolved K := by
  subst N
  rfl

/-- Address a paper resolved label on the original finite mesh. -/
def InputLayout.rowTailMode (w : Tensor P) {D : CellLayerData (parameters s) (Fin c) e m}
    (same : (l).toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) (ι : D.mesh.resolved K) :
    ((shift).mesh.cells (K.cast (congrArg CellMesh.count same).symm)).resolved :=
  ⟨ι.val, show ι.val ∈ ((l).toLayout.mesh w).resolved _ from (resolvedTransport same K).symm ▸ ι.property⟩

variable (views : RowProjectionViews v.cellPlan P) (covered : v.RowTailModes s a)
variable {degree : Fin n → ℕ} (cross : v.RowTailCross s a degree)
variable (check : (TreeCandidate.Program.certificate (v.rowTailRegions s a views covered cross)).witness)
variable {D : CellLayerData (parameters s) (Fin c) e m} (same : (l).toLayout.mesh check.val = D.mesh)

local notation "w" => check.val
local notation "Q" => (l).withCharges w D same
local notation "L" => v.cellPlan.axes l w D same
local notation "W" => v.assembly.blockTables l w D same
local notation "A" => decodeAssembly L W (cellActuatorModel Q)

/-- The fixed finite projection regions give the bulk match for the actual assembly
block. The shared row coefficient compiler supplies the evaluation identity. -/
theorem InputLayout.bulkTailMatches_of_static
    (row : (RowShift.certificate shift).witness) (rowEq : row.val = (l).toLayout.rowData w)
    (mesh : IsCellMesh D.mesh) {crossDegree : Fin D.mesh.count → ℕ}
    (bounds : CrossDegreeBounds A crossDegree)
    (sourceLinked : ∀ (K : Fin D.mesh.count) (i : Fin ((A).blocks K).rowCount)
      (ι : D.mesh.resolved K) (j : Fin 12),
      let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
      ∀ p ∈ (D.mesh.box K).rect,
        (referenceTablePoly (degree K') (read (cross K' i (InputLayout.rowTailMode s a w same K ι) j) w)).eval
          (D.mesh.box K) p = rowCrossTest Q K ((A).blocks K) i ι.val p j) :
    BulkTailMatches L W (cellActuatorModel Q) := by
  intro K i ι hi p hp j
  let K' : Fin n := K.cast (congrArg CellMesh.count same).symm
  let ι₀ : D.mesh.resolved K := ⟨ι, hi⟩
  let ι' := InputLayout.rowTailMode s a w same K ι₀
  let mode := fixedMode s a v covered K' ι'
  let deg := rowTailDegree s K' ι' (decide (j.val < 9))
  let wall := (l).toLayout.endpoints K'
  let axis := ((shift).mesh.cells K').axis
  have hAxis : axis = decide ((D.mesh.box K).r₁ = 0) := recordAxis_eq l w row rowEq same K
  have hWalls : wall.eval (.cons w .nil) = wallValues (D.mesh.box K) :=
    recordWalls_eq (l).toLayout w D.mesh same K
  have hDegree : deg = AssemblyCellBlocks.projectedDegree ((l).decodeWithPins w D same) K ι
      (decide (j.val < 9)) := (projectedDegree_eq l w same K ι (decide (j.val < 9))).symm
  have hBulk := v.cellPlan.bulkMapFor_eq l w same v.assembly.codes v.assembly.blocks K i mode j
  obtain ⟨hn, hInv, hb⟩ := v.rowTailPasses s a views covered cross check K' i ι' j
  exact bulkTailColumn_of_native_passes bounds mesh K i ι₀ j (cross K' i ι' j)
    (views.lowMapFor K' mode i j deg) (views.inverseMapFor K' mode (decide (j.val < 9)) deg)
    (v.cellPlan.bulkMapFor (l).rowCount v.assembly.blocks K' i mode j) wall w axis hAxis hWalls hDegree
    (sourceLinked K i ι₀ j) hBulk hn hInv hb p hp

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
