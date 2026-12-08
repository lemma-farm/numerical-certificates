import Translation.AssemblyEliminationBandOperands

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
open private walls_at from Translation.AssemblyEliminationBandRows
open private nativeBandPoly nativeSourcePoly from Translation.AssemblyEliminationBandOperands
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell

set_option maxHeartbeats 1500000

private theorem bandPolynomialsAt {shift : RowShift.Layout n} (l : FiniteLayout P shift k)
    (w : Tensor P) (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ) (order_eq : D.azimuthOrder = order)
    (K : Fin D.mesh.count) (ι : Label) (j : Fin 9)
    (turn : labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)
    (u : Fin (l.rowCount (K.cast (congrArg CellMesh.count same).symm))) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let F := bandFields L W K
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    let walls := l.toLayout.endpoints idx
    let a := (L.var K).symm u
    toCoeff (TreeCandidate.Program.read (nativeBandPoly p v idx ι j u) w) = F.map ι a (gradSlot j) ∧
    toCoeff (TreeCandidate.Program.read (nativeSourcePoly p v walls order idx ι j u) w) =
      F.sourcePoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι a j ∧
    toCoeff (TreeCandidate.Program.read (p.bandErrorView v walls order idx ι j u) w) =
      F.errorPoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι (B.bandWeight ι (gradSlot j)) a j := by
  intro idx L W F B walls a
  have mapExact : toCoeff (TreeCandidate.Program.read (nativeBandPoly p v idx ι j u) w) =
      F.map ι a (gradSlot j) := by
    funext x y
    change _ = coefficients (L.cell K) (W K).bandMap ι ((L.var K) ((L.var K).symm u)) (gradSlot j) x y
    rw [Equiv.apply_symm_apply]
    exact p.bandSourceView_at l w D same v K .rowMap ι u (gradSlot j) x y
  have wallsExact := walls_at l w D same K
  have az : labelAzimuth D.azimuthOrder ι = labelAzimuth order ι :=
    congrArg (fun m => labelAzimuth m ι) order_eq
  rw [az] at turn
  have potential : (fun s => toCoeff (TreeCandidate.Program.read (p.bandSourceView v idx .potential ι u s) w)) =
      F.potential ι a := by
    funext s x y
    change _ = coefficients (L.cell K) (W K).potentialSource ι ((L.var K) ((L.var K).symm u)) s x y
    rw [Equiv.apply_symm_apply]
    exact p.bandSourceView_at l w D same v K .potential ι u s x y
  have pairing : (fun s => toCoeff (TreeCandidate.Program.read (p.bandSourceView v idx .pairing ι u s) w)) =
      F.pairing ι a := by
    funext s x y
    change _ = coefficients (L.cell K) (W K).pairingSource ι ((L.var K) ((L.var K).symm u)) s x y
    rw [Equiv.apply_symm_apply]
    exact p.bandSourceView_at l w D same v K .pairing ι u s x y
  have sourceExact : toCoeff (TreeCandidate.Program.read (nativeSourcePoly p v walls order idx ι j u) w) =
      F.sourcePoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι a j := by
    unfold nativeSourcePoly
    have h := sourcePolyView_at (p.bandSourceView v idx .potential ι u) (p.bandSourceView v idx .pairing ι u)
      (lowWall walls) (highWall walls) (labelAzimuth order ι) j w (D.mesh.box K) turn.1 turn.2
      wallsExact.2.1 wallsExact.2.2
    have polys := congrArg₂ (fun (own cross : Fin 12 → Coeff (p.degree idx)) s => own s + cross s)
      potential pairing
    conv at h =>
      rhs
      rw [polys, ← az]
    exact h
  refine ⟨mapExact,sourceExact,?_⟩
  have error := errorPolyView_at (nativeSourcePoly p v walls order idx ι j u)
    (nativeBandPoly p v idx ι j u) (bandEntry p v idx ι (gradSlot j)) w
  rw [sourceExact, mapExact] at error
  have bw := bandEntry_eq p v w idx ι (gradSlot j)
  have wt := bw.trans (congrArg (fun z : (p.cell l.rowCount idx).Tables =>
    realColumn (p.cell l.rowCount idx) z.bandWeight (gradSlot j) ι)
    (v.blockTables_static l w D same K)).symm
  exact error.trans (congrArg (fun a : ℝ => F.sourcePoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι
    ((L.var K).symm u) j - (a : ℂ) • pad (F.map ι ((L.var K).symm u) (gradSlot j))) wt)

theorem CellPlan.zeroErrorView_at {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
    (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
    (p : CellPlan n) (v : p.Inputs P l.rowCount k) (order : ℕ) (order_eq : D.azimuthOrder = order)
    (K : Fin D.mesh.count) (ι : Label) (j : Fin 9) (u : Fin r)
    (turn : labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)
    (range : Values P (CMat (l.rowCount (K.cast (congrArg CellMesh.count same).symm)) r))
    (a b : Fin (p.degree (K.cast (congrArg CellMesh.count same).symm)+2)) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let F := bandFields L W K
    let B := decodeBlocks L W (AssemblyRows.cellActuatorModel (l.withCharges w D same)) K
    TreeCandidate.Program.read (p.zeroErrorView v (l.toLayout.endpoints idx) idx range order ι j u)
      w (pairCoord a b) =
      ((1 - B.bandSlack/B.bandSlack : ℝ) : ℂ) * ∑ x : Fin (l.rowCount idx),
      TreeCandidate.Program.read range w (pairCoord x u) *
      F.errorPoly (D.mesh.box K) (labelAzimuth D.azimuthOrder ι) ι
        (B.bandWeight ι (gradSlot j)) ((L.var K).symm x) j a b := by
  intro idx L W F B
  rw [CellPlan.zeroErrorView, matrixEntries_at]
  change rowComplexAt (rowMulMap _ _) w = _
  simp only [rowBinaryMap_eval, ite_true, rowRealMap_eval, binary_eval, Arithmetic.scalar,
    constant_eval, rowFiniteSum_eval, List.map_map]
  have slack : scalarAt (realEntry p v idx 14 0) w = B.bandSlack :=
    p.bandSlack_at l w D same v K
  rw [slack, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  simp only [Function.comp_apply, rowBinaryMap_eval, ite_true, entry_eval]
  have e := (bandPolynomialsAt l w D same p v order order_eq K ι j turn x).2.2
  exact congrArg (fun c : Coeff (p.degree idx+1) => TreeCandidate.Program.read range w (pairCoord x u) *
    c a b) e

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
