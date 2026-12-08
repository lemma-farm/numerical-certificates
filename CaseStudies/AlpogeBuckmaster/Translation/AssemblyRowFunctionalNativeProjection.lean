import Translation.AssemblyCellBlockStatic
import Translation.AssemblyCellLayerProjectionReplay
import Translation.TreeCandidateProgramTools

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates Breakdown.CertCell Assembly
open CellCalculusRecord (FiniteLayout)
open AssemblyRows
open TreeCandidate.Program (read)
noncomputable section

/-- Projection data use the assembly label dictionary and the same row and
strain/velocity slot order. The monomial axes are padded to a fixed capacity. -/
structure RowProjectionViews (p : CellPlan n) (P : TensorTy) where
  side : Fin n → ℕ
  low : ∀ K, TensorMap [P]
    [⟨.complex, [Fintype.card (p.modes K), p.rows K, 12, side K, side K]⟩]
  inverse : ∀ K, TensorMap [P]
    [⟨.complex, [Fintype.card (p.modes K), 2, side K * side K, side K * side K]⟩]

private def squareAddress (ι : Fin modes) (kind : Fin 2) (u v : Fin side) :
    Coord [modes, 2, side, side] :=
  Fin.cases ι (Fin.cases kind (Fin.cases u (Fin.cases v (fun i => i.elim0))))

private def below {q s : ℕ} (u : Fin q × Fin q) (h : u.1.val < s ∧ u.2.val < s) : Fin s × Fin s :=
  (⟨u.1.val, h.1⟩, ⟨u.2.val, h.2⟩)

private def readSquare (a : Tensor ⟨.complex, [modes, 2, side * side, side * side]⟩)
    (ι : Fin modes) (kind : Fin 2) (u v : ProjectionPower d) : ℂ :=
  if hu : u.1.val < side ∧ u.2.val < side then
    if hv : v.1.val < side ∧ v.2.val < side then
      a (squareAddress ι kind (finProdFinEquiv (below u hu)) (finProdFinEquiv (below v hv)))
    else 0
  else 0

private def lowAddress (ι : Fin modes) (row : Fin rows) (j : Fin 12) (u v : Fin side) :
    Coord [modes, rows, 12, side, side] :=
  Fin.cases ι (Fin.cases row (Fin.cases j (Fin.cases u (Fin.cases v (fun i => i.elim0)))))

private def readLow (a : Tensor ⟨.complex, [modes, rows, 12, side, side]⟩)
    (ι : Fin modes) (row : Fin rows) (j : Fin 12) (u : ProjectionPower d) : ℂ :=
  if h : u.1.val < side ∧ u.2.val < side then a (lowAddress ι row j (below u h).1 (below u h).2)
  else 0

variable {D : CellLayerData k C e m} {shift : RowShift.Layout n} {p : CellPlan n}
variable (l : FiniteLayout P shift k) (w : Tensor P) (same : l.toLayout.mesh w = D.mesh)

local notation "Q" => l.withCharges w D same
local notation "R" => l.decodeWithPins w D same
local notation "L" => p.axes l w D same

/-- Read each power at its physical exponent address, retaining the padded
stride when a mode has lower degree. An absent address reads zero and still
participates in the exact normal-equation and inverse checks. -/
def RowProjectionViews.tables (v : RowProjectionViews p P) (W : Tables L)
    (actuator : Fin (Q).mesh.count → ℕ → ℝ → Breakdown.Space → Breakdown.Space) :
    TailProjectionTables (decodeAssembly L W actuator) where
  low K i ι j u :=
    let K' := K.cast (congrArg CellMesh.count same).symm
    ((L).cell K).lookup (fun m => readLow (read (v.low K') w) m i j u) ι.val
  inverse K ι strain u z :=
    let K' := K.cast (congrArg CellMesh.count same).symm
    ((L).cell K).lookup (fun m => readSquare (read (v.inverse K') w) m (if strain then 0 else 1) u z) ι.val

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
