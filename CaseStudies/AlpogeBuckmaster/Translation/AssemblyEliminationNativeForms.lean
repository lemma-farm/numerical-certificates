import Translation.AssemblyEliminationNativeDominance
import Translation.AssemblyEliminationBandForms
import Translation.AssemblyEliminationTopMatrix

namespace AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
open NumericalCertificates ComplexNode TreeCandidate.Program CellPolynomials AssemblyElimination Matrix
open Breakdown.CertCell CellCalculus CellCalculusRecord Assembly
open private matrixEta from Translation.AssemblyGammaNativeResiduals
open private mesh_band_cast from Translation.AssemblyEliminationScalarProgram
noncomputable section

set_option allowUnsafeReducibility true in
attribute [local reducible] FiniteLayout.withCharges CellPlan.axes CellPlan.cell
  FiniteLayout.decodeWithPins CellCalculusRecord.withPinProfiles

private theorem square_submatrix {α : Type} (e : α ≃ Fin n) (a : Tensor (CMat n n)) :
    (decodeSquare e a).submatrix e.symm e.symm = matrixOfTensor a := by
  ext i j
  simp [decodeSquare]

private theorem reindexSchur {α : Type} [Fintype α] (e : α ≃ Fin n)
    (F : Matrix (Fin m) α ℂ) (I : Matrix (Fin m) (Fin m) ℂ) :
    (F.submatrix id e.symm)ᴴ * I * (F.submatrix id e.symm) = (Fᴴ * I * F).submatrix e.symm e.symm := by
  let ident : Fin m ≃ Fin m := Equiv.refl _
  change (Fᴴ.submatrix e.symm ident) * (I.submatrix ident ident) * F.submatrix ident e.symm = _
  rw [submatrix_mul_equiv _ _ _ ident _, submatrix_mul_equiv _ _ _ ident _]

variable {shift : RowShift.Layout n} (l : FiniteLayout P shift k) (w : Tensor P)
  (D : CellLayerData k C e m) (same : l.toLayout.mesh w = D.mesh)
  (p : CellPlan n) (v : p.Inputs P l.rowCount k)
  (order : ℕ) (order_eq : D.azimuthOrder = order) (K : Fin D.mesh.count)
  (turn : ∀ ι ∈ D.mesh.band K, labelAzimuth D.azimuthOrder ι ≠ 0 ∧ labelAzimuth D.azimuthOrder ι ^ 2 ≠ 1)

include order_eq turn in
set_option maxHeartbeats 1800000 in
theorem CellPlan.remainderView_at
    {T : TreeEntry (l.withCharges w D same) (l.decodeWithPins w D same)}
    (s : Seeds (l.withCharges w D same) (l.decodeWithPins w D same) T)
    {treeRows rangeWidth : Fin D.mesh.count → ℕ} {total treeWidth nulls : ℕ}
    (columns : ∀ K, RangeColumn T K ≃ Fin (rangeWidth K))
    (tree : SignedTree.LeafLayout T treeRows total treeWidth nulls)
    (raw : SignedTree.LeafTables (l.decodeWithPins w D same) treeRows total treeWidth nulls)
    (matchTree : raw.Matches tree)
    (tables : ∀ K, CellEnergyTables (l.withCharges w D same) K)
    (cols : Fin n → ℕ) (range : ∀ K, Values P (CMat (l.rowCount K) (cols K)))
    (energy : ∀ K, Values P (CMat (l.rowCount K) (l.rowCount K)))
    (linkEnergy :
      let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
      let e := l.paperRow w D same K
      let R := l.decodeWithPins w D same
      matrixOfTensor (TreeCandidate.Program.read (energy idx) w) =
        (EnergyLeaf.finiteEnergyLeafForm R K (tables K).basis ((tables K).mode R)).submatrix e.symm e.symm) :
    let idx : Fin n := K.cast (congrArg CellMesh.count same).symm
    let L := p.axes l w D same
    let W := v.blockTables l w D same
    let t := eliminationTable L W s columns tree raw tables K
    ((p.formViews l v order cols range energy).remainder idx).eval (.cons w .nil) =
      .cons (matrixTable (L.var K) t.remainder) .nil := by
  intro idx L W t
  let A := (decodeEntries L W s).assembly.blocks K
  let walls := l.toLayout.endpoints idx
  let labels := (shift.mesh.cells idx).band
  let e := l.paperRow w D same K
  let m := p.rowMapView v idx
  let r := p.bandRowView v walls labels order idx
  let inv := p.squareView v idx 5
  rw [readTuple]
  congr 1
  have p₀ := p.keptView_at l w D same v K false
  have p₁ := p.keptView_at l w D same v K true
  change TreeCandidate.Program.read (p.keptView v idx false) w = (W K).potentialKept at p₀
  change TreeCandidate.Program.read (p.keptView v idx true) w = (W K).pairingKept at p₁
  have topReindex : matrixOfTensor (TreeCandidate.Program.read (p.topView l v idx) w) =
      A.top.submatrix e.symm e.symm := by
    ext i j
    exact p.topView_at l w D same v K i j
  have bandReindex : matrixOfTensor (TreeCandidate.Program.read
      (p.bandEnergyView v walls labels order idx) w) =
      (bandMatrix (l.withCharges w D same) K A t.fields).submatrix e.symm e.symm := by
    ext i j
    exact p.bandEnergyView_at l w D same v order order_eq K turn i j
  have rowReindex : matrixOfTensor (TreeCandidate.Program.read m w) = A.rowMap.submatrix id e.symm := by
    ext i j
    have r := congrFun (p.rowMapView_at l w D same v K) (pairCoord i j)
    change TreeCandidate.Program.read m w (pairCoord i j) = _
    trans (W K).rowMap (pairCoord i j)
    · exact r
    · change _ = (W K).rowMap (pairCoord i (e (e.symm j)))
      rw [Equiv.apply_symm_apply]
  have turnedReindex : matrixOfTensor (TreeCandidate.Program.read r w) =
      (bandRowMatrix (l.withCharges w D same) K A t.fields).submatrix id e.symm := by
    ext i j
    exact p.bandRowView_at l w D same v order order_eq K turn i j
  have inverseReindex : matrixOfTensor (TreeCandidate.Program.read inv w) = t.rowInverse := by
    ext i j
    exact congrFun (p.squareView_at l w D same v K .inverse) (pairCoord i j)
  have schurReindex : matrixOfTensor (TreeCandidate.Program.read (schurView m r inv) w) =
      (eliminatedRowMatrix (l.withCharges w D same) K A t.fields t.rowInverse).submatrix e.symm e.symm := by
    rw [schurView_at, rowReindex, turnedReindex, inverseReindex]
    exact reindexSchur e (A.rowMap - bandRowMatrix (l.withCharges w D same) K A t.fields) t.rowInverse
  have cEq : t.cellForm = (l.decodeWithPins w D same).cellForm K :=
    congrFun (EnergyLeaf.decodeCellForms_of_treeMatches matchTree) K
  have cellReindex : matrixOfTensor (TreeCandidate.Program.read (l.cellForm idx) w) =
      t.cellForm.submatrix e.symm e.symm := by
    rw [cEq]
    ext i j
    let a := e.symm i
    let b := e.symm j
    let f := l.fields w D same
    let Q := l.withCharges w D same
    let x := f.paperRow Q same K a
    let y := f.paperRow Q same K b
    let index := Equiv.cast (l.toLayout.cellIndex_eq w idx)
    have address (v : CellVars Q (l.decode w D same) K) :
        e v = l.cellRow idx (index (f.paperRow Q same K v)) := by
      change (((f.paperRow Q same K).trans index).trans (l.cellRow idx)) v = _
      exact (Equiv.trans_apply ((f.paperRow Q same K).trans index) (l.cellRow idx) v).trans
        (congrArg (l.cellRow idx) (Equiv.trans_apply (f.paperRow Q same K) index v))
    have rawForm : f.cellForm idx x y =
        TreeCandidate.Program.read (l.cellForm idx) w
          (pairCoord (l.cellRow idx (index x)) (l.cellRow idx (index y))) := rfl
    change TreeCandidate.Program.read (l.cellForm idx) w (pairCoord i j) =
      (l.decodeWithPins w D same).cellForm K a b
    calc
      _ = TreeCandidate.Program.read (l.cellForm idx) w
          (pairCoord (l.cellRow idx (index x)) (l.cellRow idx (index y))) :=
        congrArg₂ (fun i j => TreeCandidate.Program.read (l.cellForm idx) w (pairCoord i j))
          ((e.apply_symm_apply i).symm.trans (address a))
          ((e.apply_symm_apply j).symm.trans (address b))
      _ = f.cellForm idx x y := rawForm.symm
      _ = _ := (f.paperRow_form Q same K a b).symm
  have totalReindex : matrixOfTensor (TreeCandidate.Program.read
      ((p.formViews l v order cols range energy).remainder idx) w) = t.remainder.submatrix e.symm e.symm := by
    change matrixOfTensor (TreeCandidate.Program.read
      (residualView (p.keptView v idx false) (p.keptView v idx true) (p.topView l v idx)
        (p.bandEnergyView v walls labels order idx) (schurView m r inv) (l.cellForm idx) (energy idx)) w) = _
    rw [residualView_at, p₀, p₁, topReindex, bandReindex, schurReindex, cellReindex, linkEnergy,
      ← square_submatrix e (W K).potentialKept, ← square_submatrix e (W K).pairingKept]
    rfl
  funext o
  let i : Fin (l.rowCount idx) := o 0
  let j : Fin (l.rowCount idx) := o 1
  have eta : pairCoord i j = o := matrixEta o
  rw [← eta]
  exact congrFun (congrFun totalReindex i) j

end
end AlpogeBuckmaster.Translation.AssemblyCellBlocks.Packed
