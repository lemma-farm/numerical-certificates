import Translation.AssemblyEntryChecksNativeRemainder
import Translation.AssemblyEntryChecksNativeRowInput
import Translation.CellCalculusRecordReductionPreserve
import Translation.InstanceDataReductionNativeReplay

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell Breakdown.CellLayerSystem InstanceData CellCalculusRecord
noncomputable section
set_option hygiene false
set_option maxHeartbeats 1200000
set_option maxRecDepth 2500

variable (s : Reduction.Layout n width c e m) (a : Reduction.Native.Sources s P) (w : Tensor P)
  (reps : Finset (ℤ × ℤ)) (B : ReductionEntries (Reduction.parameters s))
  (pass : AssemblyCellBlocks.Passes (Reduction.certificate s) (a.data w))
local notation "D₀" => Reduction.Native.replayData s a w reps B
local notation "l" => a.cells.forReduction s a.reduction
local notation "u" => (⟨a.data w, pass⟩ : (Reduction.certificate s).witness)

def rowFamilyWitness : (RowFamily.certificate (Reduction.rowLayout s).rowShift.rows).witness :=
  RowShift.rowWitness (Reduction.rowLayout s).rowShift (nativeRowShiftWitness s u)

theorem rowFamilyWitness_eval :
    (rowFamilyWitness s a w pass).val = read (rowFamilyInput s a) w := by
  rw [rowFamilyInput_eval]
  change RowShift.rowData (Reduction.rowLayout s).rowShift
      (nativeRowShiftWitness s u).val =
    RowShift.rowData (Reduction.rowLayout s).rowShift (Reduction.Native.rowData s (a.data w))
  rw [nativeRowShiftWitness_eval]

theorem nativeRowWitness_matches :
    (nativeRowShiftWitness s u).val = (l).toLayout.rowData w := by
  rw [nativeRowShiftWitness_eval, a.cells.reductionRows,
    CellCalculusRecord.reductionRowView_eval]
  rfl

theorem rowSource_native (same : (l).toLayout.mesh w = (D₀).mesh)
    (K : Fin (D₀).mesh.count) :
    RowSource (D := (l).withCharges w D₀ same) (Reduction.rowLayout s).rowShift.rows
      (rowFamilyInput s a) K (K.cast (congrArg CellMesh.count same).symm) w
      (rowFamilyWitness s a w pass) := by
  let J : Fin n := K.cast (congrArg CellMesh.count same).symm
  have index : @Eq (Fin n) J K := Fin.ext rfl
  change RowSource (D := (l).withCharges w D₀ same) (Reduction.rowLayout s).rowShift.rows
    (rowFamilyInput s a) K J w (rowFamilyWitness s a w pass)
  rw [index]
  let rf := (Reduction.rowLayout s).rowShift.rows
  have source := rowFamilyWitness_eval s a w pass
  have data := (source.trans (rowFamilyInput_eval s a w)).symm
  have rows : (D₀).rows = RowFamily.decodeRows rf (rowFamilyWitness s a w pass).val :=
    congrArg (RowFamily.decodeRows rf) data
  refine ⟨source, ?_, ?_, ?_, ?_⟩
  · exact congrArg (fun x => CellMesh.decodeBox (RowFamily.meshData rf x) K) data
  · intro label
    exact congrArg (fun r => r.testCount K label) rows
  · intro label i c
    exact congrArg (fun r => r.testField K label i c) rows
  · intro label
    exact congrArg (fun r => r.testWeight K label) rows

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
