import Translation.AssemblyEliminationCellPairProgram
import Translation.AssemblyEliminationProgramSound

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open Breakdown.CellCert.CellAnalysis
open private bandEntry bandEntry_eq mesh_band_cast from Translation.AssemblyEliminationScalarProgram
open private wallsOf lowWall highWall toCoeff mesh_box_cast from Translation.AssemblyEliminationCellPairProgram
noncomputable section

private def divideByReal : TensorMap [C0,R0] [C0] :=
  tensorMap [a,w] =>
    letTensor s : C0 := ∑ᵀ over [a,w] => a / Expr.toComplex w;
    yieldTensors [s]

private theorem divideByReal_at (a : Tensor C0) (b : Tensor R0) (o : Coord []) :
    (divideByReal.eval (.cons a (.cons b .nil))).get .here o = a o / (b o : ℂ) := by
  let _ : Unique (Coord []) := ⟨⟨o⟩, fun x => funext fun j => Fin.elim0 j⟩
  change (∑ p : Coord [], ∑ q : Coord [], a p / (b q : ℂ)) = _
  simp only [Fintype.sum_unique]
  rfl

private def bandGramTerm (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (order : ℕ) (K : Fin n) (ι : Label) (j : Fin 9) : Values P (CMat (p.rows K) (p.rows K)) :=
  let component (r : Fin (p.rows K)) := turnedPoly (p.rowBandView v K ι r) (lowWall walls) (highWall walls)
    (labelAzimuth order ι) j
  matrixEntries fun i i' =>
    ((pairOnCell (component i') (component i) walls).pairMaps (bandEntry p v K ι (gradSlot j))).pipeMaps divideByReal

/-- Compute the native row-band Gram from its turned polynomials on the same
physical cell and from its native gradient weights. -/
def CellPlan.bandGramView (p : CellPlan n) (v : p.Inputs P vars k) (walls : TensorMap [P] BoxWalls)
    (mesh : CellMesh.Layout n) (order : ℕ) (K : Fin n) : Values P (CMat (p.rows K) (p.rows K)) :=
  sumMatrixMaps ((mesh.cells K).band.toList.map fun ι =>
    sumMatrixMaps ((List.finRange 9).map (bandGramTerm p v walls order K ι)))

set_option maxHeartbeats 1250000 in
theorem CellPlan.bandGramView_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ) (order_eq : D.azimuthOrder = order)
    (K : Fin D.mesh.count)
    (turn : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)
    (i i' : Fin (p.rows (K.cast (congrArg CellMesh.count same).symm))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    TreeCandidate.Program.read (p.bandGramView v (l.toLayout.endpoints idx) shift.mesh order idx)
      w (pairCoord i i') = finiteBandGram (l.withCharges w D same) K B (bandFields L W K) i i' := by
  intro idx L W B
  let box := D.mesh.box K
  let walls := l.toLayout.endpoints idx
  have box_at : (l.toLayout.mesh w).box idx = box := mesh_box_cast same K
  have ends : walls.eval (.cons w .nil) = wallsOf box := by
    have h := l.toLayout.endpoints_eq w idx
    exact Eq.trans h (congrArg wallsOf box_at)
  have lo : TreeCandidate.Program.read (lowWall walls) w = fun _ => box.r₁ := by
    unfold lowWall TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, ends]
    rfl
  have hi : TreeCandidate.Program.read (highWall walls) w = fun _ => box.r₂ := by
    unfold highWall TreeCandidate.Program.read
    rw [TensorMap.pipeMaps_eval, ends]
    rfl
  have band : (shift.mesh.cells idx).band = D.mesh.band K := mesh_band_cast same K
  rw [CellPlan.bandGramView, sumMatrixMaps_at]
  rw [List.map_map]
  rw [← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset, band]
  unfold finiteBandGram
  apply Finset.sum_congr rfl
  intro ι present
  dsimp only [Function.comp_apply]
  rw [sumMatrixMaps_at, List.map_map, ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
  apply Finset.sum_congr rfl
  intro j _
  have az : labelAzimuth D.azimuthOrder ι = labelAzimuth order ι :=
    congrArg (fun m => labelAzimuth m ι) order_eq
  have hturn := turn ι present
  rw [az] at hturn
  let component (r : Fin (p.rows idx)) := turnedPoly (p.rowBandView v idx ι r)
    (lowWall walls) (highWall walls) (labelAzimuth order ι) j
  have coeffs (r : Fin (p.rows idx)) :
      toCoeff (TreeCandidate.Program.read (component r) w) =
      turned box (labelAzimuth D.azimuthOrder ι) ((bandFields L W K).row r ι) j := by
    funext a b
    have polys : (fun s => toCoeff (TreeCandidate.Program.read (p.rowBandView v idx ι r s) w)) =
        (bandFields L W K).row r ι := by
      funext s x y
      exact p.rowBandView_at l w D same v K ι r s x y
    have h := turnedPoly_at (p.rowBandView v idx ι r) (lowWall walls) (highWall walls) w box
      (labelAzimuth order ι) j hturn.1 hturn.2 lo hi a b
    conv at h =>
      rhs
      rw [polys, ← az]
    exact h
  have weight : (TreeCandidate.Program.read (bandEntry p v idx ι (gradSlot j)) w
      (fun t => Fin.elim0 t)) = B.bandWeight ι (gradSlot j) := by
    have h := bandEntry_eq p v w idx ι (gradSlot j)
    exact h.trans (congrArg (fun z : (p.cell l.rowCount idx).Tables =>
      realColumn (p.cell l.rowCount idx) z.bandWeight (gradSlot j) ι)
      (v.blockTables_static l w D same K)).symm
  change TreeCandidate.Program.read (bandGramTerm p v walls order idx ι j) w (pairCoord i i') = _
  rw [bandGramTerm, matrixEntries_at, read_pairKernel, divideByReal_at, pairOnCell_at _ _ _ _ _ ends,
    coeffs i, coeffs i', weight]
  rfl

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
