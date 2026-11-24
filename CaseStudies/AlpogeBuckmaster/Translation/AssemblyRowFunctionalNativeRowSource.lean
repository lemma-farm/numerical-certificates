import Translation.InstanceDataReductionNative
import Translation.CellCalculusRecordReduction
import Translation.InstanceDataReductionEvalArgs

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native

open NumericalCertificates
open private polynomialInput_read from Translation.InstanceDataReductionEvalArgs
noncomputable section

/-- Read the original packed row family from the same shared projection
as the cell-calculus coordinate dictionaries. -/
def rowFamilyInput (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [RowFamily.Data (rowLayout s).rowShift.rows] :=
  let g := (rowLayout s).rowShift
  let family : TensorMap [RowShift.Data g] [RowFamily.Data g.rows] :=
    tensorMap [x] =>
      letTensor rows : RowFamily.Data g.rows := RowShift.rowView g x;
      yieldTensors [rows]
  (a.reduction.pipeMaps (CellCalculusRecord.reductionRowView s)).pipeMaps family

theorem rowFamilyInput_at (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    PotentialEntry.read (rowFamilyInput s a) w =
      RowShift.rowData (rowLayout s).rowShift (rowData s (a.data w)) := by
  unfold rowFamilyInput
  simp only [PotentialEntry.read_pipe, CellCalculusRecord.reductionRowView_eval]
  rfl

/-- Read the original model coefficients without a second coefficient tensor. -/
def rowModelInput (s : Reduction.Layout n width c e m) (a : Sources s P) :
    TensorMap [P] [InstanceModel.Data s.model] :=
  a.reduction.pipeMaps (Reduction.polynomialInput s)

theorem rowModelInput_at (s : Reduction.Layout n width c e m) (a : Sources s P) (w : Tensor P) :
    PotentialEntry.read (rowModelInput s a) w = polynomialData s (a.data w) := by
  rw [rowModelInput, PotentialEntry.read_pipe]
  exact polynomialInput_read s (a.data w)

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
