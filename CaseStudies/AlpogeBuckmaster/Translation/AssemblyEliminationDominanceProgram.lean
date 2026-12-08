import Translation.AssemblyEliminationScalarProgram
import Translation.AssemblyEliminationMatrixProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates RealNode ComplexNode TreeCandidate.Program AssemblyElimination CellPolynomials
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open private realEntry evalScalar start vectorEntry_read from Translation.AssemblyEliminationScalarProgram
open private fields from Translation.AssemblyCellBlockPack
open TreeCandidate.Packed (fieldOffset)
open private gateC gateC_eq from Auxiliary.TreeGaugeKernel
noncomputable section

private def slackFactor : TensorMap [R0] [C0] :=
  tensorMap [s] =>
    letTensor z : C0 := ∑ᵀ over [s] => Expr.toComplex (1 / (1 - s));
    yieldTensors [z]

private theorem slackFactor_at (a : Tensor R0) (o : Coord []) :
    (slackFactor.eval (.cons a .nil)).get .here o = (1 - (a o : ℂ))⁻¹ := by
  let _ : Unique (Coord []) := ⟨⟨o⟩,fun x => funext fun j => Fin.elim0 j⟩
  change (∑ q : Coord [], ((1 / (1 - a q) : ℝ) : ℂ)) = _
  rw [Fintype.sum_unique]
  change ((1 / (1 - a o) : ℝ) : ℂ) = _
  simp only [one_div, Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one]

def scaleMatrix (r c : ℕ) : TensorMap [C0,CMat r c] [CMat r c] :=
  tensorMap [z,a] =>
    letTensor m : CMat r c := ∑ᵀ (i,j) over [z,a[i,j] as x] => z*x;
    yieldTensors [m]

theorem scaleMatrix_at (z : Tensor C0) (a : Tensor (CMat r c)) (i : Fin r) (j : Fin c) (o : Coord []) :
    ((scaleMatrix r c).eval (.cons z (.cons a .nil))).get .here (pairCoord i j) =
      z o * a (pairCoord i j) := by
  let _ : Unique (Coord []) := ⟨⟨o⟩,fun x => funext fun j => Fin.elim0 j⟩
  change (∑ q : Coord [], ∑ u : Coord [r,c], z q * a u * gateC i (u 0) * gateC j (u 1)) = _
  rw [Fintype.sum_unique, sumMatrix]
  change (∑ h : Fin r, ∑ k : Fin c, z o * a (pairCoord h k) * gateC i h * gateC j k) = _
  simp [gateC_eq, mul_ite]

/-- Evaluate the dominance matrix on the same native row block and band slack
as the inverse and scalar guards. -/
def CellPlan.dominanceView (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n)
    (gram : Values P (CMat (p.rows K) (p.rows K))) : Values P (CMat (p.rows K) (p.rows K)) :=
  let m := ((p.squareView v K 4).pairMaps (p.squareView v K 3)).pipeMaps (matrixDifference (p.rows K))
  let scaled := (((realEntry p v K 14 0).pipeMaps slackFactor).pairMaps gram).pipeMaps
    (scaleMatrix (p.rows K) (p.rows K))
  (m.pairMaps scaled).pipeMaps (matrixDifference (p.rows K))

theorem CellPlan.dominanceView_at (p : CellPlan n) (v : p.Inputs P vars k) (K : Fin n)
    (gram : Values P (CMat (p.rows K) (p.rows K))) (w : Tensor P) (i j : Fin (p.rows K)) :
    TreeCandidate.Program.read (p.dominanceView v K gram) w (pairCoord i j) =
      TreeCandidate.Program.read (p.squareView v K 4) w (pairCoord i j) -
      TreeCandidate.Program.read (p.squareView v K 3) w (pairCoord i j) -
      (1 - (evalScalar (TreeCandidate.Program.read (realEntry p v K 14 0) w) : ℂ))⁻¹ *
        TreeCandidate.Program.read gram w (pairCoord i j) := by
  let o : Coord [] := fun j => Fin.elim0 j
  rw [CellPlan.dominanceView, read_pairKernel, matrixDifference_eval, read_pairKernel, matrixDifference_eval]
  rw [read_pairKernel, scaleMatrix_at _ _ i j o, read_pipeMaps]
  have a : TreeCandidate.Program.read slackFactor (TreeCandidate.Program.read (realEntry p v K 14 0) w) o =
      (1 - (evalScalar (TreeCandidate.Program.read (realEntry p v K 14 0) w) : ℂ))⁻¹ :=
    slackFactor_at _ o
  rw [a]


theorem CellPlan.bandSlack_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (K : Fin D.mesh.count) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    evalScalar (TreeCandidate.Program.read (realEntry p v idx 14 0) w) = B.bandSlack := by
  intro idx L W B
  change _ = (W K).cellScalars (vecCoord 0)
  have eq := congrArg (fun a : (p.cell l.rowCount idx).Tables => a.cellScalars (vecCoord 0))
    (v.blockTables_static l w D same K)
  refine Eq.trans ?_ eq.symm
  rw [realEntry, read_pipeMaps]
  exact vectorEntry_read (TreeCandidate.Program.read v.blocks w)
    (fieldOffset (start p l.rowCount idx) (fields (p.cell l.rowCount idx)) 14) (0 : Fin 8)

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
