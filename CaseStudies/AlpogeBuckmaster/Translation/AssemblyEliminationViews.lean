import Translation.AssemblyEliminationSchurProgram
import Translation.AssemblyEliminationProgramSound

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open TreeCandidate.Packed (complexMatrix fieldOffset)
open private fields from Translation.AssemblyCellBlockPack
open private start staticTable from Translation.AssemblyEliminationScalarProgram
noncomputable section

/-- Project an original kept form from the packed assembly. The checked
variants of this address are field zero for potential and field one for pairing. -/
def CellPlan.keptView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) (pairing : Bool) :
    Values P (CMat (vars K) (vars K)) :=
  v.blocks.pipeMaps (complexMatrix (fieldOffset (start p vars K) (fields (p.cell vars K))
    (if pairing then 1 else 0)))

def CellPlan.rowMapView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n) :
    Values P (CMat (p.rows K) (vars K)) :=
  v.blocks.pipeMaps (complexMatrix (fieldOffset (start p vars K) (fields (p.cell vars K)) 2))

section
variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
  (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
  (p : CellPlan n) (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count)

theorem CellPlan.keptView_at (pairing : Bool) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let t := v.blockTables l w D same K
    TreeCandidate.Program.read (p.keptView v idx pairing) w =
      if pairing then t.pairingKept else t.potentialKept := by
  intro idx t
  have h : t = staticTable p v w idx := v.blockTables_static l w D same K
  rw [h, CellPlan.keptView, read_pipeMaps]
  cases pairing <;> rfl

theorem CellPlan.rowMapView_at :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    TreeCandidate.Program.read (p.rowMapView v idx) w = (v.blockTables l w D same K).rowMap := by
  intro idx
  rw [v.blockTables_static l w D same K, CellPlan.rowMapView, read_pipeMaps]
  rfl

inductive SquareField where | weight | full | inverse
def SquareField.index : SquareField → ℕ
  | .weight => 3
  | .full => 4
  | .inverse => 5

def SquareField.select (j : SquareField) (a : CellAxes) (W : a.Tables) :
    Tensor (CMat a.rows a.rows) :=
  match j with
  | .weight => W.rowWeight
  | .full => W.rowFull
  | .inverse => W.rowInverse

theorem CellPlan.squareView_at (j : SquareField) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    TreeCandidate.Program.read (p.squareView v idx j.index) w =
      j.select (p.cell l.rowCount idx) (v.blockTables l w D same K) := by
  intro idx
  rw [v.blockTables_static l w D same K, CellPlan.squareView, read_pipeMaps]
  cases j <;> rfl

end

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
