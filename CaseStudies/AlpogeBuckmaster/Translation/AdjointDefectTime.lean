import Certificate.AdjointDefectTime
import Translation.AdjointDefectDensity
import Auxiliary.AdjointEnclosureField
import Translation.ProfileTime

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape Breakdown.AdjointDefect
open MeasureTheory
open ShiftEnclosure (vectorTensor)
open ProfileTime (atPoint)
open private scalar_tuple from Translation.AdjointDefectDensity
noncomputable section

set_option maxHeartbeats 650000

private theorem adjointTimeArgs_eval (s : AdjointShape.Layout k) (w : Tensor (AdjointShape.Data s))
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (j : Fin k) :
    (adjointTimeArgs s j).eval (sampleArgs w q σ y) =
      .cons (AdjointShape.fieldData s w j) (.cons (fun _ => 0)
        (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))) := rfl

/-- The finite Fourier derivative equals the paper's time derivative
at every point of the decoded adjoint field, including chart boundaries. -/
theorem adjointTime_eval (s : AdjointShape.Layout k) (w : (AdjointShape.certificate s).witness)
    (j : Fin k) (hj : j ∈ AdjointShape.activeSet s)
    (agree : ProfileField.AgreesWithPaper s.chart (s.members j) (AdjointShape.fieldData s w.val j))
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) :
    ((adjointTimeArgs s j).pipeMaps (ProfileTime.evaluate s.chart (s.members j))).eval (sampleArgs w.val q σ y) =
      .cons (vectorTensor (timeDerivative (shapeInfoField (AdjointShape.decode s w.val).params
        ((AdjointShape.decode s w.val).field j)) σ y)) .nil := by
  let Z := AdjointShape.decode s w.val
  let field := AdjointShape.fieldWitness s w j hj
  rw [TensorMap.pipeMaps_eval, adjointTimeArgs_eval]
  let vals := (ProfileTime.evaluate s.chart (s.members j)).eval
    (.cons field.val (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))
  change vals = _
  have coord (i : Fin 3) : vals.get .here (vecCoord i) =
      timeDerivative (shapeInfoField Z.params (Z.field j)) σ y i := by
    have derivative : HasDerivAt (fun t => shapeInfoField Z.params (Z.field j) t y)
        (WithLp.toLp 2 fun i => vals.get .here (vecCoord i)) σ := by
      apply ProfileTime.coordinates_hasDerivAt
      intro l
      have h := ProfileTime.evaluate_hasDerivAt s.chart (s.members j) field (fun _ => 0) σ y l
      have exactForm (t : ℝ) :
          atPoint (ProfileField.evaluate s.chart (s.members j)) field.val (fun _ => 0) t y l =
            shapeInfoField Z.params (Z.field j) t y l :=
        AdjointEnclosure.adjoint_evaluate s w.val j agree t y l
      have function_eq :
          (fun t => atPoint (ProfileField.evaluate s.chart (s.members j)) field.val (fun _ => 0) t y l) =
            (fun t => shapeInfoField Z.params (Z.field j) t y l) := funext exactForm
      rw [function_eq] at h
      simpa only [vals, ProfileTime.atPoint, ProfileTime.input] using h
    exact (congrArg (fun v : Space => v i) derivative.deriv).symm
  generalize hv : vals = out at coord ⊢
  cases out with | cons value out =>
  cases out
  congr 1
  funext u
  have hu : u = vecCoord (u 0) := by
    funext i
    exact Fin.cases rfl (fun h => Fin.elim0 h) i
  exact (congrArg value hu).trans (coord (u 0))

theorem adjointTimeDensity_eval (s : AdjointShape.Layout k) (w : (AdjointShape.certificate s).witness)
    (j : Fin k) (hj : j ∈ AdjointShape.activeSet s)
    (agree : ProfileField.AgreesWithPaper s.chart (s.members j) (AdjointShape.fieldData s w.val j))
    (q : Fin k → ℝ) (σ : ℝ) (y : Space) (o : Coord []) :
    ((adjointTimeDensity s j).eval (sampleArgs w.val q σ y)).get .here o =
      ‖y‖^2 * ‖timeDerivative (shapeInfoField (AdjointShape.decode s w.val).params
        ((AdjointShape.decode s w.val).field j)) σ y‖^2 := by
  simp only [adjointTimeDensity, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval,
    adjointTime_eval s w j hj agree]
  exact weightedDensity_eval _ _ o

/-- The actual time derivative is measurable because the checked finite
Fourier evaluator represents it at every point. -/
theorem adjointTime_measurable (s : AdjointShape.Layout k) (w : (AdjointShape.certificate s).witness)
    (j : Fin k) (hj : j ∈ AdjointShape.activeSet s)
    (agree : ProfileField.AgreesWithPaper s.chart (s.members j) (AdjointShape.fieldData s w.val j)) :
    AEStronglyMeasurable (Function.uncurry (timeDerivative (shapeInfoField (AdjointShape.decode s w.val).params
      ((AdjointShape.decode s w.val).field j)))) volume := by
  let f := (adjointTimeArgs s j).pipeMaps (ProfileTime.evaluate s.chart (s.members j))
  have h := vectorProgram_measurable f w.val (fun _ => 0)
  have exactForm : (fun p : ℝ × Space => WithLp.toLp 2
      (fun i : Fin 3 => (f.eval (sampleArgs w.val (fun _ => 0) p.1 p.2)).get .here (vecCoord i))) =
      Function.uncurry (timeDerivative (shapeInfoField (AdjointShape.decode s w.val).params
        ((AdjointShape.decode s w.val).field j))) := by
    funext p
    unfold f
    rw [adjointTime_eval s w j hj agree]
    rfl
  rw [exactForm] at h
  exact h.aestronglyMeasurable

/-- The checked radial cap for the differentiated packed adjoint gives the
time-dual bound. The factor two is the paper's weighted remainder factor. -/
theorem time_dual_of_checks (a : AdjointShape.Layout k) (w : (AdjointShape.certificate a).witness)
    (j : Fin k) (hj : j ∈ AdjointShape.activeSet a)
    (agree : ProfileField.AgreesWithPaper a.chart (a.members j) (AdjointShape.fieldData a w.val j))
    (s : EnergyLayout (AdjointShape.Data a) m k)
    (pass : ∀ xs, (energyCertificate (s.withDensity (adjointTimeDensity a j))).premise.Mem w.val xs →
      (energyCertificate (s.withDensity (adjointTimeDensity a j))).conclusion.Mem w.val xs)
    (origin : vectorEntry (read s.knots w.val) 0 = 0)
    (ordered : ∀ i < m+1, vectorEntry (read s.knots w.val) i < vectorEntry (read s.knots w.val) (i+1)) :
    DualBounded (timeDerivative (shapeInfoField (AdjointShape.decode a w.val).params
      ((AdjointShape.decode a w.val).field j))) (2 * cap s w.val) := by
  let W := shapeInfoField (AdjointShape.decode a w.val).params ((AdjointShape.decode a w.val).field j)
  let e : EnergyChecks w.val m (Set.univ : Set (Fin k → ℝ))
      (fun _ σ y => ‖y‖^2 * ‖timeDerivative W σ y‖^2) (cap s w.val) := {
    layout := s.withDensity (adjointTimeDensity a j)
    pass := pass
    origin := origin
    ordered := ordered
    cap_eq := rfl
    density_le := fun q _ σ _ y => le_of_eq (density_sample_eq s (adjointTimeDensity a j) w.val q σ y _
      (scalar_tuple _ _ (adjointTimeDensity_eval a w j hj agree q σ y))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm }
  refine dual_of_weighted _ _ (mul_nonneg (by norm_num) e.nonneg) (adjointTime_measurable a w j hj agree) ?_
  have half : (2 * cap s w.val) / 2 = cap s w.val := by ring
  rw [half]
  exact e.bound_const

end
end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
