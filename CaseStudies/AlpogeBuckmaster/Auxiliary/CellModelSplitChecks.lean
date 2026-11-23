import Certificate.CellModelSplit
import Auxiliary.FarFieldVort
import Auxiliary.FrozenEnclosureSamples
import Translation.DefectFieldsCoordinates
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.CellModelSplit
open NumericalCertificates RealNode DefectFields Breakdown
open ShiftEnclosure (vectorTensor)
open private vectorMargin from Certificate.CellModelSplit
open private applyMat_eval waveMargin_eval from Auxiliary.FarFieldVort
open private scalarCoord scalar_reindex sumScalar from Auxiliary.DefectFields
open private withInputs withBound from NumericalCertificates.DSL
open private clm_coord from Translation.DefectFieldsCoordinates
open private reference_sample from Auxiliary.FrozenEnclosureSamples
open private query from Auxiliary.ShiftFields

noncomputable section

def vectorInputs (full model : Space) (b ε : ℝ) : Tuple Tensor [V3,V3,R0,R0] :=
  .cons (vectorTensor full) (.cons (vectorTensor model) (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))

def linearInputs (full model : Space →L[ℝ] Space) (u : Space) (b ε : ℝ) :
    Tuple Tensor [J3,J3,V3,R0,R0] :=
  .cons (fun v => full (unitVector (v 1)) (v 0))
    (.cons (fun v => model (unitVector (v 1)) (v 0))
      (.cons (vectorTensor u) (.cons (fun _ => b) (.cons (fun _ => ε) .nil))))

private theorem vectorMargin_eval (d b ε : Slot Γ R0) (env : Tuple Tensor Γ) (o : Coord []) :
    (vectorMargin d b ε).eval env o =
      env.get b scalarCoord - Real.sqrt (env.get d scalarCoord) + env.get ε scalarCoord := by
  change (∑ d' : Coord [], ∑ b' : Coord [], ∑ ε' : Coord [],
    (env.get b b' - Real.sqrt (env.get d d') + env.get ε ε')) = _
  simp_rw [scalar_reindex, sumScalar]

attribute [local irreducible] Step.eval in
theorem vectorError_eval (full model : Space) (b ε : ℝ) (o : Coord []) :
    (vectorError.eval (vectorInputs full model b ε)).get .here o = b - ‖full-model‖ + ε := by
  conv_lhs =>
    arg 1
    arg 1
    unfold vectorError withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, vectorMargin_eval]
  rw [ShiftEnclosure.distance_eval _ _ _ model full (fun _ => rfl) (fun _ => rfl),
    Real.sqrt_sq (norm_nonneg _)]
  rfl

private theorem vecCoord_eta (x : Coord [3]) : vecCoord (x 0) = x := by
  funext j
  exact Fin.cases rfl (fun l => Fin.elim0 l) j

attribute [local irreducible] Step.eval in
theorem linearError_eval (full model : Space →L[ℝ] Space) (u : Space) (b ε : ℝ) (o : Coord []) :
    (linearError.eval (linearInputs full model u b ε)).get .here o =
      b * ‖u‖ - ‖full u-model u‖ + ε := by
  conv_lhs =>
    arg 1
    arg 1
    unfold linearError withInputs
    whnf
    dsimp only [withBound]
  simp only [TensorMap.eval, selectTensors, Tuple.get, waveMargin_eval]
  rw [ShiftEnclosure.normSq_eval _ _ u (fun _ => rfl)]
  rw [ShiftEnclosure.distance_eval _ _ _ (model u) (full u)]
  · rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    rfl
  · intro x
    nth_rw 1 [← vecCoord_eta x]
    simp only [applyMat_eval, Tuple.get, linearInputs]
    exact (clm_coord model u _).symm
  · intro x
    nth_rw 1 [← vecCoord_eta x]
    simp only [applyMat_eval, Tuple.get, linearInputs]
    exact (clm_coord full u _).symm

private theorem scalar_positive (x : Tuple Tensor [R0]) :
    allPositive [[]] x ↔ 0 < x.get .here scalarCoord := by
  cases x with | cons a xs =>
  cases xs
  constructor
  · exact fun h => h.1 scalarCoord
  · intro h
    refine ⟨fun o => ?_, trivial⟩
    exact (scalar_reindex a o).symm ▸ h

/-- All positive slacks recover exactly the weak vector norm bound. -/
theorem vectorError_iff (full model : Space) (b : ℝ) :
    (∀ ε > 0, allPositive [[]] (vectorError.eval (vectorInputs full model b ε))) ↔
      ‖full-model‖ ≤ b := by
  simp only [scalar_positive, vectorError_eval]
  rw [← nonnegative_iff_positive_slack, sub_nonneg]

/-- Universal test directions give the paper's operator norm. -/
theorem linearError_iff (full model : Space →L[ℝ] Space) (b : ℝ) (hb : 0 ≤ b) :
    (∀ u ε, 0 < ε → allPositive [[]] (linearError.eval (linearInputs full model u b ε))) ↔
      ‖full-model‖ ≤ b := by
  simp only [scalar_positive, linearError_eval, ← nonnegative_iff_positive_slack, sub_nonneg]
  constructor
  · intro pass
    exact (full-model).opNorm_le_bound hb pass
  · intro bound u
    exact (full-model).le_of_opNorm_le bound u

def referenceInputs (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (σ : ℝ) (y model : Space) (b ε : ℝ) :
    Tuple Tensor [ShiftEnclosure.Data s,R0,V3,V3,R0,R0] :=
  .cons w (.cons (fun _ => σ) (.cons (vectorTensor y) (.cons (vectorTensor model)
    (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))))

attribute [local irreducible] ShiftEnclosure.referenceField ShiftEnclosure.referenceAt in
theorem referenceVelocityError_eval (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (σ : ℝ) (y model : Space) (b ε : ℝ) :
    (referenceVelocityError s).eval (referenceInputs s w σ y model b ε) =
      vectorError.eval (vectorInputs (ShiftEnclosure.referenceAt s w σ y) model b ε) := by
  simp only [referenceVelocityError, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  change vectorError.eval (((ShiftEnclosure.referenceField s).eval (query s w (fun _ => 0) σ y)).append
    (.cons (vectorTensor model) (.cons (fun _ => b) (.cons (fun _ => ε) .nil)))) = _
  rw [reference_sample]
  rfl

end
end AlpogeBuckmaster.Translation.CellModelSplit
