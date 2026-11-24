import Auxiliary.TreeRowReasonSplit
import Translation.TreeRowReasonPoly

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode Breakdown.CertCell Assembly
open Breakdown.CellCert.CellCoordinates (keyOf SkeletonKey)
open ComplexNode (CMat CVec)
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D} {T : TreeEntry D R}

private def address (coord : I ≃ Fin vars) (a : Option I) : ℤ :=
  a.elim (-1) (fun j => (coord j).val)

private theorem address_eq (coord : I ≃ Fin vars) (a : Option I) (i : Fin vars) :
    (i.val : ℤ) = address coord a ↔ a = some (coord.symm i) := by
  cases a with
  | none => simp [address]
  | some j =>
    constructor
    · intro h
      change (i.val : ℤ) = ((coord j).val : ℤ) at h
      have hi : i = coord j := Fin.ext (by exact_mod_cast h)
      simp [hi]
    · intro h
      simp [Option.some.inj h, address]

private def parts (coord : I ≃ Fin vars) (re im : Option I) (conjugate : Bool) : Tensor (CVec vars) :=
  ((partMap vars conjugate (address coord re) (address coord im)).eval .nil).get .here

private theorem parts_eval (coord : I ≃ Fin vars) (re im : Option I) (conjugate : Bool) (i : Fin vars) :
    parts coord re im conjugate (vecCoord i) = partVec re im conjugate (coord.symm i) := by
  classical
  unfold parts
  rw [partMap_eval]
  have select (part : Option I) : (if (i.val : ℤ) = address coord part then (1 : ℝ) else 0) =
      if part = some (coord.symm i) then 1 else 0 := by
    by_cases h : part = some (coord.symm i)
    · have yes := (address_eq coord part i).2 h
      simp only [ite_eq_left h, ite_eq_left yes]
    · have no : (i.val : ℤ) ≠ address coord part := fun eq => h ((address_eq coord part i).1 eq)
      simp only [ite_eq_right h, ite_eq_right no]
  simp only [select]
  by_cases hr : re = some (coord.symm i) <;> by_cases hi : im = some (coord.symm i) <;>
    cases conjugate <;> apply Complex.ext <;> simp [partVec, hr, hi]

private def fluxVector (coord : T.Slaved ≃ Fin vars) (rad : Bool) (lev : ℝ) (w : SplitChoice T)
    (j : Fin w.tiles) : Tensor (CVec vars) :=
  let lo := parts coord (w.fre j 0) (w.fim j 0) w.evaluation.conj
  let hi := parts coord (w.fre j 1) (w.fim j 1) w.evaluation.conj
  if rad then
    ((radialTileFlux vars).eval (.cons lo (.cons hi (.cons (scalar lev) (.cons (scalar (w.ttest j 0 0)) .nil))))).get .here
  else
    let first := parts coord (w.re j 1) (w.im j 1) w.evaluation.conj
    ((horizontalTileFlux vars).eval (.cons lo (.cons hi (.cons first (.cons (scalar (w.ttest j 0 0))
      (.cons (scalar (w.ttest j 1 0)) (.cons (scalar (w.ttest j 1 1)) .nil))))))).get .here

private theorem fluxVector_eval (coord : T.Slaved ≃ Fin vars) (rad : Bool) (lev : ℝ) (w : SplitChoice T)
    (j : Fin w.tiles) (i : Fin vars) :
    fluxVector coord rad lev w j (vecCoord i) = RowEntry.tileFlux rad lev w j (coord.symm i) := by
  cases rad <;> simp [fluxVector, RowEntry.tileFlux, radialTileFlux_eval, horizontalTileFlux_eval, parts_eval,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul]

private def tile (coord : T.Slaved ≃ Fin vars) (rad : Bool) (lev : ℝ) (w : SplitChoice T)
    (j : Fin w.tiles) : Tensor (CVec vars) :=
  let coef : Tensor (Vec (w.tdeg+1)) := fun o => w.coef j (o 0).val
  let ordinary : Tensor (CMat (w.tdeg+1) vars) := fun o =>
    parts coord (w.re j (o 0).val) (w.im j (o 0).val) w.evaluation.conj (vecCoord (o 1))
  let special : Tensor (CVec vars) := if w.flux j then fluxVector coord rad lev w j else fun _ => 0
  ((tileTerms (w.tdeg+1) vars (w.flux j)).eval (.cons coef (.cons ordinary (.cons special .nil)))).get .here

private theorem tile_eval (coord : T.Slaved ≃ Fin vars) (rad : Bool) (lev : ℝ) (w : SplitChoice T)
    (j : Fin w.tiles) (a : Fin vars) :
    tile coord rad lev w j (vecCoord a) =
      ∑ i ∈ Finset.range (w.tdeg+1), (w.coef j i : ℂ) * RowEntry.tileVec rad lev w j i (coord.symm a) := by
  unfold tile
  rw [tileTerms_eval]
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => (w.coef j i : ℂ) * RowEntry.tileVec rad lev w j i (coord.symm a))]
  apply Finset.sum_congr rfl
  intro i _
  change (w.coef j i.val : ℂ) *
    (if w.flux j = true ∧ i.val = 0 then
      (if w.flux j then fluxVector coord rad lev w j else fun _ => 0) (vecCoord a)
     else parts coord (w.re j i.val) (w.im j i.val) w.evaluation.conj (vecCoord a)) = _
  by_cases h : w.flux j = true ∧ i.val = 0
  · rw [ite_eq_left h, ite_eq_left h.1, fluxVector_eval]
    simp only [RowEntry.tileVec, ite_eq_left h]
  · rw [ite_eq_right h, parts_eval]
    simp only [RowEntry.tileVec, ite_eq_right h]

/-- The checked row target assembled from the split witness's tile coefficients and part addresses. -/
def splitTarget (coord : T.Slaved ≃ Fin vars) (rad : Bool) (lev : ℝ) (w : SplitChoice T) : T.Slaved → ℂ :=
  let tiles : Tensor (CMat w.tiles vars) := fun o => tile coord rad lev w (o 0) (vecCoord (o 1))
  let row := ((sumTiles w.tiles vars).eval (.cons tiles (.cons (scalar w.evaluation.sign) .nil))).get .here
  fun a => row (vecCoord (coord a))

theorem splitTarget_eq (coord : T.Slaved ≃ Fin vars) (rad : Bool) (lev : ℝ) (w : SplitChoice T) :
    splitTarget coord rad lev w = (w.evaluation.sign : ℂ) •
      ∑ j, ∑ i ∈ Finset.range (w.tdeg+1), (w.coef j i : ℂ) • RowEntry.tileVec rad lev w j i := by
  funext a
  unfold splitTarget
  rw [sumTiles_eval]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change tile coord rad lev w j (vecCoord (coord a)) = _
  rw [tile_eval, Equiv.symm_apply_apply]

/-- Nonempty tiles, positive tile lengths, and exact joins with the original edge. -/
structure SplitGeometryChecks (lo hi : ℝ) (w : SplitChoice T) : Prop where
  tiles_pos : 0 < w.tiles
  widths : ∀ j, 0 < (tileWidth.eval (.cons (scalar (w.tlo j)) (.cons (scalar (w.thi j)) .nil))).get
    .here (fun i => Fin.elim0 i)
  joins : ∀ j j' : Fin w.tiles, j.val+1 = j'.val → TileJoinChecks (w.thi j) (w.tlo j')
  left : ∀ j : Fin w.tiles, j.val = 0 → TileJoinChecks (w.tlo j) lo
  right : ∀ j : Fin w.tiles, j.val+1 = w.tiles → TileJoinChecks (w.thi j) hi

def splitTileKey (w : SplitChoice T) (key : SkeletonKey) (j : Fin w.tiles) (i : ℕ) : SkeletonKey :=
  keyWithMode w.evaluation.label.1 (retileKey (w.tlo j) (w.thi j) (w.ttest j) i key)

/-- The native keys, omissions and flux choices used by the split computation. -/
structure SplitKeyChecks (ι : ℤ × ℤ) (key : SkeletonKey) (rad : Bool) (lev : ℝ) (w : SplitChoice T) : Prop where
  evaluation : IsKeyEvaluation ι key w.evaluation
  retained : ¬ T.gauge.DeletedOmitted ι key
  tile_retained : ∀ j, ∀ i ∈ Finset.range (w.tdeg+1), w.coef j i ≠ 0 →
    ¬ T.gauge.DeletedOmitted w.evaluation.label (splitTileKey w key j i)
  parts : ∀ j, ∀ i ∈ Finset.range (w.tdeg+1), w.coef j i ≠ 0 → ¬ (w.flux j = true ∧ i = 0) →
    PartBound T w.evaluation.label (splitTileKey w key j i) false (w.re j i) ∧
    PartBound T w.evaluation.label (splitTileKey w key j i) true (w.im j i)
  flux : ∀ j, w.flux j = true → keyVelNormal key ∧ w.evaluation.sign = 1 ∧
    ((w.evaluation.label = ι ∧ w.evaluation.conj = false) ∨ (w.evaluation.label = -ι ∧ w.evaluation.conj = true)) ∧
    (∀ e : Fin 2, PartBound T w.evaluation.label (.stream (streamEnds (RowEntry.tileSeg rad lev w j) e)) false (w.fre j e) ∧
      PartBound T w.evaluation.label (.stream (streamEnds (RowEntry.tileSeg rad lev w j) e)) true (w.fim j e)) ∧
    (rad = true → lev ≠ 0) ∧ (rad = false → w.ttest j 1 0 ≠ 0 ∧
      PartBound T w.evaluation.label (splitTileKey w key j 1) false (w.re j 1) ∧
      PartBound T w.evaluation.label (splitTileKey w key j 1) true (w.im j 1))

/-- The same decoded row satisfies the paper's split reason after the finite geometry and polynomial tests. -/
theorem splitRow_of_checks (W : RowEntry D R T) (K : Fin D.mesh.count) (d : CellCalculus.CellVar D.mesh K (R.layouts K))
    (w : SplitChoice T) (coord : T.Slaved ≃ Fin vars)
    {rad : Bool} {lev lo hi : ℝ} {t : ℕ → ℕ → ℝ} {deg : ℕ}
    (side : sideKeyGeom (keyOf ((R.layouts K).layout d.1.1) d.2) = some (rad,lev,lo,hi,t,deg))
    (geom : SplitGeometryChecks lo hi w)
    (keys : SplitKeyChecks d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) rad lev w)
    (poly : SplitPolyChecks rad lev lo hi t deg w) (row : W.rowVec K d = splitTarget coord rad lev w) :
    W.SplitRow K d w := by
  unfold RowEntry.SplitRow
  rw [side]
  refine ⟨keys.evaluation, geom.tiles_pos, keys.retained, keys.tile_retained, ?_,
    fun j j' h => (geom.joins j j' h).equal, fun j h => (geom.left j h).equal,
    fun j h => (geom.right j h).equal, split_test_of_checks poly, keys.parts, keys.flux, ?_⟩
  · intro j
    exact sub_pos.mp (by simpa only [tileWidth_eval] using geom.widths j)
  · exact row.trans (splitTarget_eq coord rad lev w)

theorem accounted_split_of_checks (W : RowEntry D R T) (K : Fin D.mesh.count)
    (d : CellCalculus.CellVar D.mesh K (R.layouts K)) (w : SplitChoice T) (coord : T.Slaved ≃ Fin vars)
    {rad : Bool} {lev lo hi : ℝ} {t : ℕ → ℕ → ℝ} {deg : ℕ} (reason : W.reason K d = .split w)
    (side : sideKeyGeom (keyOf ((R.layouts K).layout d.1.1) d.2) = some (rad,lev,lo,hi,t,deg))
    (geom : SplitGeometryChecks lo hi w)
    (keys : SplitKeyChecks d.1.1 (keyOf ((R.layouts K).layout d.1.1) d.2) rad lev w)
    (poly : SplitPolyChecks rad lev lo hi t deg w) (row : W.rowVec K d = splitTarget coord rad lev w) :
    W.Accounted K d := by
  simpa only [RowEntry.Accounted, reason] using splitRow_of_checks W K d w coord side geom keys poly row

end
end AlpogeBuckmaster.Translation.TreeRowReason
