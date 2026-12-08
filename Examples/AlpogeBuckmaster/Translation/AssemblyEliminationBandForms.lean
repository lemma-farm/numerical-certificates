import Translation.AssemblyEliminationBandError

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly Breakdown.CellCert.CellAnalysis
open private bandEntry bandEntry_eq mesh_band_cast realEntry evalScalar from Translation.AssemblyEliminationScalarProgram
open private wallsOf lowWall highWall mesh_box_cast from Translation.AssemblyEliminationCellPairProgram
open private toCoeff from Translation.AssemblyEliminationBandEnergyProgram
open private BandSource.read from Translation.AssemblyEliminationBandProjection
open private pad from Translation.AssemblyEliminationFields
open private pairingMatrix from Translation.AssemblyEliminationMatrices
open AssemblyRows (rowComplexAt rowRealMap rowMulMap rowAddMap rowFiniteSum rowBinaryMap_eval rowFiniteSum_eval rowRealMap_eval)
open AssemblyGamma.NativeTensor (entry entry_eval)
open CellReductionCredit (constant scalarAt scalarCoord constant_eval)
open CellReductionPivot (binary binary_eval Arithmetic)
open private onBand_at walls_at from Translation.AssemblyEliminationBandRows
open private nativeBandPoly nativeSourcePoly from Translation.AssemblyEliminationBandOperands
open private bandPolynomialsAt from Translation.AssemblyEliminationBandError
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

set_option maxHeartbeats 1500000

theorem CellPlan.bandEnergyView_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ) (order_eq : D.azimuthOrder = order)
    (K : Fin D.mesh.count)
    (turn : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)
    (i h : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    TreeCandidate.Program.read
      (p.bandEnergyView v (l.toLayout.endpoints idx) (shift.mesh.cells idx).band order idx)
      w (pairCoord i h) = bandMatrix (l.withCharges w D same) K B (bandFields L W K)
        ((L.var K).symm i) ((L.var K).symm h) := by
  intro idx L W B
  let walls := l.toLayout.endpoints idx
  have ends := (walls_at l w D same K).1
  have band : (shift.mesh.cells idx).band = D.mesh.band K := mesh_band_cast same K
  rw [CellPlan.bandEnergyView, onBand_at, band]
  unfold bandMatrix
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro ι mem
  apply Finset.sum_congr rfl
  intro j _
  let M := nativeBandPoly p v idx ι j
  let S := nativeSourcePoly p v walls order idx ι j
  let E := p.bandErrorView v walls order idx ι j
  have left := bandPolynomialsAt l w D same p v order order_eq K ι j (turn ι mem) i
  have right := bandPolynomialsAt l w D same p v order order_eq K ι j (turn ι mem) h
  have bw : scalarAt (bandEntry p v idx ι (gradSlot j)) w = B.bandWeight ι (gradSlot j) :=
    (bandEntry_eq p v w idx ι (gradSlot j)).trans (congrArg (fun z : (p.cell l.rowCount idx).Tables =>
      realColumn (p.cell l.rowCount idx) z.bandWeight (gradSlot j) ι)
      (v.blockTables_static l w D same K)).symm
  have bs : scalarAt (realEntry p v idx 14 0) w = B.bandSlack := p.bandSlack_at l w D same v K
  rw [matrixEntries_at]
  change rowComplexAt (rowAddMap _ _) w = _
  simp only [rowBinaryMap_eval, ite_true, rowRealMap_eval, binary_eval, Arithmetic.scalar,
    constant_eval, bw, bs]
  have pair (d e : ℕ) (a : Values P (PolyTensor d)) (b : Values P (PolyTensor e)) :
      TreeCandidate.Program.read (pairOnCell a b walls) w scalarCoord =
        polynomialPairing (D.mesh.box K) (ofCoeff (toCoeff (TreeCandidate.Program.read a w)))
          (ofCoeff (toCoeff (TreeCandidate.Program.read b w))) :=
    pairOnCell_at a b walls w (D.mesh.box K) ends scalarCoord
  change (↑(B.bandWeight ι (gradSlot j)) : ℂ) * rowComplexAt (pairOnCell (M h) (M i) walls) w +
    ((↑((-2 : ℤ) : ℝ) : ℂ) * rowComplexAt (pairOnCell (S h) (M i) walls) w +
      (↑(((-1 : ℤ) : ℝ) / (B.bandWeight ι (gradSlot j) * B.bandSlack)) : ℂ) *
        rowComplexAt (pairOnCell (E h) (E i) walls) w) = _
  have mm := (pair _ _ (M h) (M i)).trans
    (congrArg₂ (fun (a b : Coeff (p.degree idx)) =>
      polynomialPairing (D.mesh.box K) (ofCoeff a) (ofCoeff b)) right.1 left.1)
  have sm := (pair _ _ (S h) (M i)).trans
    (congrArg₂ (fun (a : Coeff (p.degree idx + 1)) (b : Coeff (p.degree idx)) =>
      polynomialPairing (D.mesh.box K) (ofCoeff a) (ofCoeff b)) right.2.1 left.1)
  have ee := (pair _ _ (E h) (E i)).trans
    (congrArg₂ (fun (a b : Coeff (p.degree idx + 1)) =>
      polynomialPairing (D.mesh.box K) (ofCoeff a) (ofCoeff b)) right.2.2 left.2.2)
  simp only [rowComplexAt, mm, sm, ee, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, pairingMatrix]
  let fields := bandFields L W K
  let box := D.mesh.box K
  let frequency := labelAzimuth D.azimuthOrder ι
  let weight := B.bandWeight ι (gradSlot j)
  let slack := B.bandSlack
  let m := fun x => ofCoeff (fields.map ι ((L.var K).symm x) (gradSlot j))
  let err := fun x => ofCoeff (fields.errorPoly box frequency ι weight ((L.var K).symm x) j)
  let gram := polynomialPairing box (m h) (m i)
  let source := polynomialPairing box (ofCoeff (fields.sourcePoly box frequency ι ((L.var K).symm h) j)) (m i)
  let residual := polynomialPairing box (err h) (err i)
  change (weight : ℂ) * gram + ((↑((-2 : ℤ) : ℝ) : ℂ) * source +
      (↑(((-1 : ℤ) : ℝ) / (weight * slack)) : ℂ) * residual) =
    (weight : ℂ) * gram - 2 * source - (↑((weight * slack)⁻¹ : ℝ) : ℂ) * residual
  norm_num [neg_div, one_div] <;> ring

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
