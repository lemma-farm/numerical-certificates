import Translation.AssemblyEliminationNativeViews

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open private matrixEta from Translation.AssemblyGammaNativeResiduals
open private mesh_band_cast from Translation.AssemblyEliminationScalarProgram
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
  (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
  (p : CellPlan n) (v : p.Inputs P l.rowCount k)
  (order : ℕ) (order_eq : D.azimuthOrder = order) (K : Fin D.mesh.count)
  (turn : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)

include order_eq turn in
set_option maxHeartbeats 850000 in
theorem CellPlan.dominanceNative_at (cols : Fin n → ℕ)
    (range : ∀ K, Values P (CMat (l.rowCount K) (cols K)))
    (energy : ∀ K, Values P (CMat (l.rowCount K) (l.rowCount K))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    TreeCandidate.Program.read ((p.formViews l v order cols range energy).dominance idx) w =
      fun o => B.rowFull (o 0) (o 1) - B.rowWeight (o 0) (o 1) -
        (1 - (B.bandSlack : ℂ))⁻¹ * finiteBandGram (l.withCharges w D same) K B (bandFields L W K) (o 0) (o 1) := by
  intro idx L W B
  funext o
  let i : Fin (p.rows idx) := o 0
  let j : Fin (p.rows idx) := o 1
  have eta : pairCoord i j = o := matrixEta o
  rw [← eta]
  change TreeCandidate.Program.read
    (p.dominanceView v idx (p.bandGramView v (l.toLayout.endpoints idx) shift.mesh order idx)) w
      (pairCoord i j) =
      B.rowFull i j - B.rowWeight i j -
        (1 - (B.bandSlack : ℂ))⁻¹ * finiteBandGram (l.withCharges w D same) K B (bandFields L W K) i j
  rw [CellPlan.dominanceView_at, p.bandSlack_at l w D same v K,
    p.bandGramView_at l w D same v order order_eq K turn]
  have full := p.squareView_at l w D same v K .full
  have weighted := p.squareView_at l w D same v K .weight
  dsimp only [SquareField.index, SquareField.select] at full weighted
  rw [full, weighted]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
