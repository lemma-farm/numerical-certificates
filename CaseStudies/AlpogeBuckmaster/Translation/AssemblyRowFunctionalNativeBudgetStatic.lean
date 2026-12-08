import Translation.AssemblyRowFunctionalNativeBudgetPacked

namespace AlpogeBuckmaster.Translation.AssemblyRows

open NumericalCertificates RealNode ComplexNode TreeCandidate.Program
open Breakdown.CertCell CellCalculus Assembly AssemblyCellBlocks AssemblyCellBlocks.Packed
open CellReductionCredit (ScalarMap constant)
open AssemblyEntryChecksNative (vectorEntry)
open TreeCandidate.Packed (fieldOffset realVector realMatrix)
open private fields from Translation.AssemblyCellBlockPack
open private errorMargin pairMargin leafMargin from Translation.AssemblyRowFunctionalNativeBudgetPacked
noncomputable section

variable {shift : RowShift.Layout n} (l : CellCalculusRecord.FiniteLayout P shift k)
  {p : CellPlan n} (v : p.Inputs P l.rowCount k)

private def costOffset (K : Fin n) (i : ℕ) : ℕ :=
  let start := ((List.finRange n).take K.val |>.map fun h => (fields (p.cell l.rowCount h)).sum).sum
  fieldOffset start (fields (p.cell l.rowCount K)) i

def staticRowCellCost (K : Fin n) (j : Fin 8) : ScalarMap P :=
  (v.blocks.pipeMaps (realVector (costOffset l (p := p) K 14))).pipeMaps (vectorEntry j)

def staticRowModeCost (K : Fin n) (label : ℤ × ℤ) (j : Fin 13) : ScalarMap P :=
  if h : label ∈ p.modes K then
    CellReductionPivot.entry
      (v.blocks.pipeMaps (realMatrix (costOffset l (p := p) K 13))) (p.modeIndex K ⟨label,h⟩) j
  else constant 0

variable (ms : InstanceModel.Layout n) (model : Values P (InstanceModel.Data ms)) (pi : ScalarMap P)

/-- These are the numerical operand maps with widths, cells and modes fixed
by the common layout before it reads any candidate. -/
def staticRowBudgetOperands : RowBudgetOperands P n where
  cell := staticRowCellCost l v
  mode := staticRowModeCost l v
  errors K j := errorMargin ms model K (![0,4,1,5,8] j)
  long _ _ := constant 0
  leaf K := leafMargin l.leaf K
  pairSlack K := pairMargin l K
  group K j b :=
    if h : j < (v.couplingCodes K).groups then NativeProgram.groupCapView (v.coupling K) ⟨j,h⟩ b
    else constant 0
  pi := pi

/-- Apart from transporting the cell index, the actual decoded records use
the fixed operand views verbatim. -/
theorem staticRowBudgetOperands_eq (w : Tensor P) (D : CellLayerData k C e m)
    (same : l.toLayout.mesh w = D.mesh) :
    (congrArg CellMesh.count same) ▸ (staticRowBudgetOperands l v ms model pi) =
      packedBudgetOperands l w D same v ms model pi := by
  rcases D with ⟨cert, pieces, bounds, given, hess, labels, order, mesh, rows, data, errors,
    charges, pins, actuators, coercivity, form, pinWeight⟩
  change l.toLayout.mesh w = mesh at same
  subst mesh
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyRows
