import Translation.AssemblyRowFunctionalNativeRowSource
import Translation.AssemblyEntryChecksNativeRowGram

namespace AlpogeBuckmaster.Translation.AssemblyEntryChecksNative

open NumericalCertificates TreeCandidate.Program InstanceData
open private reductionRowWitness_val from Translation.CellCalculusRecordReduction
noncomputable section

abbrev rowFamilyInput := @Reduction.Native.rowFamilyInput
abbrev nativeRowShiftWitness := @CellCalculusRecord.reductionRowWitness

theorem rowFamilyInput_eval (s : Reduction.Layout n width c e m) (a : Reduction.Native.Sources s P)
    (w : Tensor P) :
    read (rowFamilyInput s a) w =
      RowShift.rowData (Reduction.rowLayout s).rowShift (Reduction.Native.rowData s (a.data w)) :=
  Reduction.Native.rowFamilyInput_at s a w

theorem nativeRowShiftWitness_eval (s : Reduction.Layout n width c e m)
    (w : (Reduction.certificate s).witness) :
    (nativeRowShiftWitness s w).val = Reduction.Native.rowData s w.val :=
  reductionRowWitness_val s w

end
end AlpogeBuckmaster.Translation.AssemblyEntryChecksNative
