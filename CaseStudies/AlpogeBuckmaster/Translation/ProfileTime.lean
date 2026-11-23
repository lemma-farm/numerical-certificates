import Auxiliary.ProfileTimeTensor
import Translation.NonaxisKey
import Translation.AxisKey
import Translation.DecodedProfileEval

namespace AlpogeBuckmaster.Translation.ProfileTime
open NumericalCertificates RealNode ProfileField Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
noncomputable section

/-- The finite fourier evaluator is differentiable in time even at chart
knots and on the axis, where spatial differentiation needs more care. -/
theorem evaluate_hasDerivAt (c : Chart) (rs : List Member) (w : (ProfileField.certificate c rs).witness)
    (q : Tensor (Vec c.parameters)) (σ : ℝ) (y : Space) (i : Fin 3) :
    HasDerivAt (fun s => atPoint (ProfileField.evaluate c rs) w.val q s y i)
      (atPoint (ProfileTime.evaluate c rs) w.val q σ y i) σ := by
  unfold ProfileField.evaluate ProfileTime.evaluate
  apply sum_hasDerivAt
  intro pre r post h
  subst rs
  let P := movedShapeParams c (pre++r::post) w.val q
  let A := ((givenJets c (pre++r::post) w.val).data r.paperKey).toAmp
  refine member_hasDerivAt c r _ q P A σ y i ?_
  intro s x
  cases r with
  | nonaxis g k hm hr hp => exact ProfileField.nonaxis_evaluate c pre post g k hm hr hp w q s x i
  | axis g high l k ht hx =>
    have h := ProfileField.axisEvaluate_member c pre post g high l k ht hx w q s x
    exact congrArg (fun z : Tuple Tensor [ProfileKey.C3] => z.get .here (vecCoord i)) h

theorem coordinates_hasDerivAt {W : ℝ → Space} (σ : ℝ) (d : Fin 3 → ℝ)
    (h : ∀ i, HasDerivAt (fun s => W s i) (d i) σ) :
    HasDerivAt W (WithLp.toLp 2 d) σ := by
  let lift := (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap
  have hp : HasDerivAt (fun s : ℝ => fun i : Fin 3 => W s i) d σ :=
    hasDerivAt_pi.2 h
  exact lift.hasFDerivAt.comp_hasDerivAt σ hp

/-- The derivative table agrees with the actual decoded shape field with the
same parameter query as the original evaluator. -/
theorem evaluate_paper_hasDerivAt (c : Chart) (rs : List Member)
    (w : (ProfileField.certificate c rs).witness) (agree : AgreesWithPaper c rs w.val)
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space) (i : Fin 3) :
    let v : Tensor (Vec c.parameters) := fun u => q (u 0)
    HasDerivAt (fun s => shapeInfoField (movedShapeParams c rs w.val v) (givenJets c rs w.val).model s y i)
      (atPoint (ProfileTime.evaluate c rs) w.val v σ y i) σ := by
  intro v
  have h := evaluate_hasDerivAt c rs w v σ y i
  have point (s : ℝ) : atPoint (ProfileField.evaluate c rs) w.val v s y i =
      shapeInfoField (movedShapeParams c rs w.val v) (givenJets c rs w.val).model s y i :=
    agree q s y i
  simpa only [point] using h

theorem evaluate_eq_timeDeriv (c : Chart) (rs : List Member)
    (w : (ProfileField.certificate c rs).witness) (agree : AgreesWithPaper c rs w.val)
    (q : Fin c.parameters → ℝ) (σ : ℝ) (y : Space) (i : Fin 3) :
    let v : Tensor (Vec c.parameters) := fun u => q (u 0)
    atPoint (ProfileTime.evaluate c rs) w.val v σ y i =
      timeDeriv (shapeInfoField (movedShapeParams c rs w.val v) (givenJets c rs w.val).model) σ y i := by
  intro v
  have h := coordinates_hasDerivAt σ _ (fun j => evaluate_paper_hasDerivAt c rs w agree q σ y j)
  exact (congrArg (fun z : Space => z i) h.deriv).symm

end
end AlpogeBuckmaster.Translation.ProfileTime
