import Translation.InstanceDataReductionNativeInputs
import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.AssemblyRowFunctionalNativeBandViews
import Translation.AssemblyRowFunctionalNativeBandReplay
import Translation.AssemblyRowFunctionalNativeActuatorCapViews

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates ComplexNode TreeCandidate.Program
open Breakdown.CertCell Assembly CellCalculus CellCalculusRecord
open AssemblyRows AssemblyRows.NativeBand AssemblyCellBlocks AssemblyCellBlocks.Packed
open private padTransport from Translation.AssemblyRowFunctionalNativeBandViews
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2400

variable {n width c e m : ℕ} {P : TensorTy}
variable (s : Reduction.Layout n width c e m) (a : Sources s P) (v : InputLayout s a)
variable (degree : Fin n → ℕ)
local notation "shift" => RowActuators.Layout.rowShift (rowLayout s)

def InputLayout.rowCodeLabel (K : Fin n) (i : Fin (v.cellPlan.rows K)) : ℤ × ℤ :=
  ((v.assembly.codes K).rowLabels i 0, (v.assembly.codes K).rowLabels i 1)

def InputLayout.rowCodeTest (K : Fin n) (i : Fin (v.cellPlan.rows K)) : ℕ :=
  (v.assembly.codes K).rowTests i

/-- The stored test and both model fields use the same finite label lookup
as the compiled band and weighted-projection checks. -/
def InputLayout.crossColumnMap
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (label : ℤ × ℤ) (j : Fin 12) :
    Coefficients P (degree K + degree K) :=
  let α := v.rowCodeLabel s a K i - label
  let model := rowModelInput s a
  crossTerm j (fun c => modelCoefficientTerm s.model model K .velocity α c.val (degree K))
    (fun c => modelCoefficientTerm s.model model K .vorticity α c.val (degree K))
    (fun c => rowCoefficientTerm (shift).rows (rowFamilyInput s a) K (v.rowCodeLabel s a K i)
      (v.rowCodeTest s a K i) c (degree K))

variable (w : Tensor P)
local notation "I" => InputLayout.inputs s a v w
local notation "A" => CellLayerEntries.assembly (I).Y

/-- The code labels and test addresses are those read by the actual assembly
decoder, so the polynomial program uses the same row indexing. -/
theorem InputLayout.rowCodeLabel_eq (K : Fin n) (i : Fin (v.cellPlan.rows K)) :
    ((A).blocks K).rowLabel i = v.rowCodeLabel s a K i := by
  let l := a.cells.forReduction s a.reduction
  let b := entries s a v.shells v.offset w
  let D := replayData s a w v.reps b
  let same := cellMesh s a w v.reps b
  let Q := l.withCharges w D same
  let L := v.cellPlan.axes l w D same
  let view := (v.cellPlan.width_axes l w D same).symm ▸ v.assembly.blocks
  let codes (K : Fin (I).D.mesh.count) := v.assembly.codes (K.cast (congrArg CellMesh.count same).symm)
  exact NativeProgram.packed_actuatorRowLabel L codes view w (cellActuatorModel Q) K i

theorem InputLayout.rowCodeTest_eq (K : Fin n) (i : Fin (v.cellPlan.rows K)) :
    ((A).blocks K).rowTest i = v.rowCodeTest s a K i := rfl


/-- The same twelve contractions are reused in the band, resolved coupling
and projected tail replays. -/
theorem InputLayout.crossColumnMap_at (bounds : CrossDegreeBounds A degree)
    (K : Fin n) (i : Fin (v.cellPlan.rows K)) (label : ℤ × ℤ)
    (hmode : label ∈ (I).D.mesh.band K ∪ (I).D.mesh.resolved K) (j : Fin 12)
    (hlabel : ((A).blocks K).rowLabel i = v.rowCodeLabel s a K i)
    (htest : ((A).blocks K).rowTest i = v.rowCodeTest s a K i) :
    tableCoeff (read (v.crossColumnMap s a degree K i label j) w) =
      rowCrossCoefficients bounds K i label hmode j := by
  let α := v.rowCodeLabel s a K i - label
  have vel (c : Fin 3) : InstanceModel.polynomial s.model (read (rowModelInput s a) w)
      K .velocity α c.val = (I).D.model.velocity.comp K (((A).blocks K).rowLabel i-label) c := by
    rw [hlabel]
    change InstanceModel.polynomial s.model (PotentialEntry.read (rowModelInput s a) w)
      K .velocity α c.val = _
    rw [rowModelInput_at]
    rfl
  have curl (c : Fin 3) : InstanceModel.polynomial s.model (read (rowModelInput s a) w)
      K .vorticity α c.val = (I).D.model.vorticity.comp K (((A).blocks K).rowLabel i-label) c := by
    rw [hlabel]
    change InstanceModel.polynomial s.model (PotentialEntry.read (rowModelInput s a) w)
      K .vorticity α c.val = _
    rw [rowModelInput_at]
    rfl
  have test (c : Fin 3) :
      (RowFamily.decodeRows (shift).rows (read (rowFamilyInput s a) w)).testField K
        (v.rowCodeLabel s a K i) (v.rowCodeTest s a K i) c =
      rowTestPoly (I).D K ((A).blocks K) i c := by
    change (RowFamily.decodeRows (shift).rows (PotentialEntry.read (rowFamilyInput s a) w)).testField K
      (v.rowCodeLabel s a K i) (v.rowCodeTest s a K i) c = _
    rw [rowFamilyInput_at, ← hlabel, ← htest]
    rfl
  unfold rowCrossCoefficients
  rw [InputLayout.crossColumnMap, crossTerm_read]
  have hp (c : Fin 3) := bounds.test K i c
  have hv (c : Fin 3) := bounds.velocity K i label hmode c
  have hc (c : Fin 3) := bounds.vorticity K i label hmode c
  congr 1
  · funext c
    exact (modelCoefficientTerm_read _ _ _ _ _ _ _ _ ((vel c).symm ▸ hv c)).trans
      (padTransport (vel c) _ (hv c))
  · funext c
    exact (modelCoefficientTerm_read _ _ _ _ _ _ _ _ ((curl c).symm ▸ hc c)).trans
      (padTransport (curl c) _ (hc c))
  · funext c
    exact (rowCoefficientTerm_read _ _ _ _ _ _ _ _ ((test c).symm ▸ hp c)).trans
      (padTransport (test c) _ (hp c))

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
