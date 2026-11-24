import Translation.AssemblyEliminationCellPairProgram

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly Breakdown.CellCert.CellAnalysis
open private mesh_band_cast from Translation.AssemblyEliminationScalarProgram
open private wallsOf lowWall highWall mesh_box_cast toCoeff from Translation.AssemblyEliminationCellPairProgram
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

set_option maxHeartbeats 1500000

private def onBand (labels : Finset Label) (f : Label → Fin 9 → Values P (CMat r c)) :
    Values P (CMat r c) :=
  sumMatrixMaps (labels.toList.map fun ι => sumMatrixMaps ((List.finRange 9).map (f ι)))

private theorem onBand_at (labels : Finset Label) (f : Label → Fin 9 → Values P (CMat r c))
    (w : Tensor P) (i : Fin r) (j : Fin c) :
    TreeCandidate.Program.read (onBand labels f) w (pairCoord i j) =
      ∑ ι ∈ labels, ∑ a : Fin 9, TreeCandidate.Program.read (f ι a) w (pairCoord i j) := by
  rw [onBand, sumMatrixMaps_at, List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset]
  apply Finset.sum_congr rfl
  intro ι _
  dsimp only [Function.comp_apply]
  rw [sumMatrixMaps_at, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  rfl

def CellPlan.bandRowView (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (labels : Finset Label) (order : ℕ) (K : Fin n) :
    Values P (CMat (p.rows K) (vars K)) :=
  onBand labels fun ι j =>
    matrixEntries fun i u => pairOnCell
      (p.bandSourceView v K .rowMap ι u (gradSlot j))
      (turnedPoly (p.rowBandView v K ι i) (lowWall walls) (highWall walls) (labelAzimuth order ι) j)
      walls

private theorem walls_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh) (K : Fin D.mesh.count) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let a := l.toLayout.endpoints idx
    a.eval (.cons w .nil) = wallsOf (D.mesh.box K) ∧
      TreeCandidate.Program.read (lowWall a) w = (fun _ => (D.mesh.box K).r₁) ∧
      TreeCandidate.Program.read (highWall a) w = (fun _ => (D.mesh.box K).r₂) := by
  intro idx a
  have h := l.toLayout.endpoints_eq w idx
  have eq : a.eval (.cons w .nil) = wallsOf (D.mesh.box K) :=
    h.trans (congrArg wallsOf (mesh_box_cast same K))
  refine ⟨eq, ?_, ?_⟩
  · unfold lowWall TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, eq]
    rfl
  · unfold highWall TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, eq]
    rfl

theorem CellPlan.bandRowView_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ) (order_eq : D.azimuthOrder = order)
    (K : Fin D.mesh.count)
    (turn : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)
    (i : Fin (p.rows (K.cast (congrArg CellMesh.count same).symm)))
    (u : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    TreeCandidate.Program.read
      (p.bandRowView v (l.toLayout.endpoints idx) (shift.mesh.cells idx).band order idx)
      w (pairCoord i u) = bandRowMatrix (l.withCharges w D same) K B (bandFields L W K) i ((L.var K).symm u) := by
  intro idx L W B
  let box := D.mesh.box K
  let walls := l.toLayout.endpoints idx
  have endpoints := walls_at l w D same K
  have band : (shift.mesh.cells idx).band = D.mesh.band K := mesh_band_cast same K
  rw [CellPlan.bandRowView, onBand_at, band]
  unfold bandRowMatrix
  apply Finset.sum_congr rfl
  intro ι hι
  apply Finset.sum_congr rfl
  intro j _
  have az : labelAzimuth D.azimuthOrder ι = labelAzimuth order ι :=
    congrArg (fun m => labelAzimuth m ι) order_eq
  have hturn := turn ι hι
  rw [az] at hturn
  have source : toCoeff (TreeCandidate.Program.read (p.bandSourceView v idx .rowMap ι u (gradSlot j)) w) =
      (bandFields L W K).map ι ((L.var K).symm u) (gradSlot j) := by
    funext x y
    change _ = coefficients (L.cell K) (W K).bandMap ι ((L.var K) ((L.var K).symm u)) (gradSlot j) x y
    rw [Equiv.apply_symm_apply]
    exact p.bandSourceView_at l w D same v K .rowMap ι u (gradSlot j) x y
  have poly : (fun s => toCoeff (TreeCandidate.Program.read (p.rowBandView v idx ι i s) w)) =
      (bandFields L W K).row i ι := by
    funext s x y
    exact p.rowBandView_at l w D same v K ι i s x y
  have row : toCoeff (TreeCandidate.Program.read
      (turnedPoly (p.rowBandView v idx ι i) (lowWall walls) (highWall walls) (labelAzimuth order ι) j) w) =
      turned box (labelAzimuth D.azimuthOrder ι) ((bandFields L W K).row i ι) j := by
    funext x y
    have h := turnedPoly_at (p.rowBandView v idx ι i) (lowWall walls) (highWall walls) w box
      (labelAzimuth order ι) j hturn.1 hturn.2 endpoints.2.1 endpoints.2.2 x y
    conv at h =>
      rhs
      rw [poly, ← az]
    exact h
  rw [matrixEntries_at, pairOnCell_at _ _ _ _ _ endpoints.1, source, row]

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
