import Translation.AssemblyCellBlockPack
import Translation.CellCalculusRecordRows
import Translation.CellCalculusRecordPins

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode Breakdown.CertCell CellCalculus CellCalculusRecord
open private fields from Translation.AssemblyCellBlockPack
noncomputable section

/-- All array sizes for the assembly are fixed on the native mesh before the
candidate is quantified. The number of variables comes from the cell layout. -/
structure CellPlan (n : ℕ) where
  rows : Fin n → ℕ
  modes : Fin n → Finset Label
  modeIndex : ∀ K, (modes K) ≃ Fin (Fintype.card (modes K))
  degree : Fin n → ℕ
  tailDegree : Fin n → ℕ

def CellPlan.cell (p : CellPlan n) (vars : Fin n → ℕ) (K : Fin n) : CellAxes :=
  ⟨vars K, p.rows K, p.modes K, p.modeIndex K, p.degree K, p.tailDegree K⟩

def CellPlan.width (p : CellPlan n) (vars : Fin n → ℕ) : ℕ :=
  ((List.finRange n).map fun K => (fields (p.cell vars K)).sum).sum

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)

/-- Use the cell-form row equivalence for both the tree and the assembly.
Changing a pin profile on a closed face preserves these row coordinates. -/
def CellPlan.axes (p : CellPlan n) : Axes (l.withCharges w D same) (l.decodeWithPins w D same) where
  cell K := p.cell l.rowCount (K.cast (congrArg CellMesh.count same).symm)
  var K := l.paperRow w D same K

private theorem sum_cast {n m : ℕ} (h : n = m) (f : Fin n → ℕ) :
    ((List.finRange m).map fun i => f (i.cast h.symm)).sum = ((List.finRange n).map f).sum := by
  subst m
  rfl

theorem CellPlan.width_axes (p : CellPlan n) :
    Packed.width (p.axes l w D same) = p.width l.rowCount :=
  @sum_cast n D.mesh.count (congrArg CellMesh.count same) (fun K => (fields (p.cell l.rowCount K)).sum)

/-- Read the actual paper cell tables from a map whose input and output shapes
were both fixed before any candidate values were supplied. -/
def CellPlan.tables (p : CellPlan n) (c : ∀ K, Codes (p.cell l.rowCount K))
    (view : TensorMap [P] [CVec (p.width l.rowCount)]) :
    Tables (p.axes l w D same) :=
  let shape := p.width_axes l w D same
  Packed.tables (p.axes l w D same) (fun K => c (K.cast (congrArg CellMesh.count same).symm))
    (shape.symm ▸ view) w

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
