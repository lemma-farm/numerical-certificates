import Certificate.ReductionScalarBudgets
import Certificate.WeightDerivativeMaximum

namespace AlpogeBuckmaster.Translation.DefectRows
open NumericalCertificates RealNode
open ReductionAdjoint (Layout)

private def cellRadiusProgram (s : RowFamily.Layout n) (i : Fin n) :
    TensorMap [RowFamily.Data s] [R0] :=
  tensorMap [w] =>
    letTensor r : R0 := CellRows.endpoint w (CellMesh.wall i 1);
    letTensor z : R0 := CellRows.endpoint w (CellMesh.wall i 3);
    letTensor radius : R0 := ∑ᵀ over [r,z] => r+z;
    yieldTensors [radius]

/-- Use the outer radial and height walls of each cell, with zero for an empty mesh. -/
def meshRadiusProgram (s : RowFamily.Layout n) : TensorMap [RowFamily.Data s] [R0] :=
  WeightEnclosure.maxScalarMaps (List.ofFn (cellRadiusProgram s))

/-- The row-family table inside the shared budget prefix. -/
def budgetRowInput (s : Layout n) :
    TensorMap [ReductionScalarBudgets.Data s] [RowFamily.Data (ReductionScalars.shape s).rowShift.rows] :=
  let l := ReductionScalars.shape s
  let rows : TensorMap [RowShift.Data l.rowShift] [RowFamily.Data l.rowShift.rows] :=
    tensorMap [w] =>
      letTensor v : RowFamily.Data l.rowShift.rows := RowShift.rowView l.rowShift w;
      yieldTensors [v]
  (AppendBlock.prefixMap _ 2).pipeMaps ((ReductionScalarBudgets.shapeView s).pipeMaps
    ((ShapeCandidate.baseInput l).pipeMaps ((RowActuators.rowInput l).pipeMaps rows)))

def budgetMeshRadiusProgram (s : Layout n) : TensorMap [ReductionScalarBudgets.Data s] [R0] :=
  (budgetRowInput s).pipeMaps (meshRadiusProgram (ReductionScalars.shape s).rowShift.rows)

def budgetRowScaleProgram (s : Layout n) : TensorMap [ReductionScalarBudgets.Data s] [R0] :=
  (DefectBudgetCandidate.shiftInput (ReductionScalars.shape s)
    (ReductionScalarBudgets.shapeView s)).pipeMaps
    (tensorMap [w] =>
      letTensor scale : R0 := ShiftEnclosure.readAt w ScalarField.rowBound.column;
      yieldTensors [scale])

def budgetRowBoundProgram (s : Layout n) : TensorMap [ReductionScalarBudgets.Data s] [R0] :=
  (AppendBlock.suffixMap _ 2).pipeMaps
    (tensorMap [caps] =>
      letTensor bound : R0 := ShiftEnclosure.readAt caps 1;
      yieldTensors [bound])

end AlpogeBuckmaster.Translation.DefectRows
