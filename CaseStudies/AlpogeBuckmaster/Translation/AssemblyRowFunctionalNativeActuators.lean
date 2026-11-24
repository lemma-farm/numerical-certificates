import Translation.AssemblyRowActuatorModel
import Translation.PairSurrogateActuator
import Translation.WeightEnclosureNorms
import Translation.AssemblyRowFunctionals
import Auxiliary.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open Breakdown.CertCell.GivenShape
open MeasureTheory NumericalCertificates RealNode ComplexNode
open PairSurrogate FourierReference CellPolynomials
noncomputable section

variable {D : CellLayerData k C e m} {R : CellCalculus.CellCalculusEntry D}

abbrev RowEnvelopeViews (A : AssemblyEntry D R) (degree : ℕ) (P : TensorTy) :=
  ∀ K, (A.blocks K).actuatorRows → Fin k → TensorMap [P] [CMat (degree+1) (degree+1)]

def rowEnvelopePoly {A : AssemblyEntry D R} (a : RowEnvelopeViews A degree P) (w : Tensor P)
    (K : Fin D.mesh.count) (ι : (A.blocks K).actuatorRows) (i : Fin k) : CellPoly where
  deg := degree
  coef u v := ((a K ι i).eval (.cons w .nil)).get .here (pairCoord u v)

/-- The error compares the true modal evaluator with the cell's decoded actuator polynomial. -/
def rowActuatorDifference (s : Sampler D) (K : Fin D.mesh.count) (ι : ℤ × ℤ) (i : Fin k)
    (p : ℝ × ℝ) (c : Fin 3) : ℂ :=
  ((s.velocity i ι).eval (velocityInputs (s.data i) 0 (planePoint p))).get .here (vecCoord c) -
    (actuatorModelPoly D K ι i c).eval (D.mesh.box K) p

theorem rowActuatorDifference_eq (s : Sampler D) (K : Fin D.mesh.count) (ι : ℤ × ℤ) (i : Fin k)
    (p : ℝ × ℝ) (c : Fin 3) :
    rowActuatorDifference s K ι i p c = labelVel D.azimuthOrder ι (D.cert.actuator i) p c -
      (actuatorModelPoly D K ι i c).eval (D.mesh.box K) p := by
  rw [rowActuatorDifference, s.readVelocity]
  rfl

def actuatorEnvelopeMoment (K : CellBox) (E : CellPoly) : ℝ :=
  (polynomialPairing K E E).re

/-- Active rows use polynomial envelopes. Off rows require their model coefficient to agree exactly. -/
structure RowActuatorChecks (A : AssemblyEntry D R) (s : Sampler D)
    (a : RowEnvelopeViews A degree P) (w : Tensor P) : Prop where
  point : ∀ K (ι : (A.blocks K).actuatorRows) i, ∀ p ∈ (D.mesh.box K).rect, ∀ ε > 0,
    allPositive [[]] ((WeightEnclosure.amplitudeRows 3).eval (WeightEnclosure.amplitudeArguments
      (rowActuatorDifference s K ι.1 i p) ‖(rowEnvelopePoly a w K ι i).eval (D.mesh.box K) p‖ ε))
  budget : WeakMargins (fun K => (A.blocks K).actuatorErr -
    ∑ ι : (A.blocks K).actuatorRows, ∑ i, actuatorEnvelopeMoment (D.mesh.box K) (rowEnvelopePoly a w K ι i))
  offRows : ∀ K (j : Fin (A.blocks K).rowCount), (A.blocks K).rowLabel j ∉ (A.blocks K).actuatorRows →
    ∀ i, ∀ p ∈ (D.mesh.box K).rect,
      TreeGauge.EntriesVanish (fun o : Coord [1,3] => rowActuatorDifference s K ((A.blocks K).rowLabel j) i p (o 1))

private theorem cellPoly_continuous (box : CellBox) (E : CellPoly) : Continuous (E.eval box) := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

private theorem envelopeEnergy_eq (box : CellBox) (valid : IsCellBox box) (E : CellPoly) :
    actuatorEnvelopeMoment box E = ∫ p in box.rect, p.1 * ‖E.eval box p‖ ^ 2 := by
  have hc := cellPoly_continuous box E
  have hi : IntegrableOn (fun x : ℝ × ℝ => (x.1 : ℂ) * (E.eval box x * starRingEnd ℂ (E.eval box x))) box.rect := by
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    fun_prop
  rw [actuatorEnvelopeMoment, polynomialPairing_eq box valid]
  calc
    _ = ∫ p in box.rect, ((p.1 : ℂ) * (E.eval box p * starRingEnd ℂ (E.eval box p))).re :=
      (integral_re hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      rw [Complex.mul_conj']
      simp [← Complex.ofReal_pow, ← Complex.ofReal_mul]

private theorem continuous_planePoint : Continuous planePoint := by
  have eq : planePoint = fun p => p.1 • unitVector 0 + p.2 • unitVector 2 := by
    funext p
    ext j
    fin_cases j <;> norm_num [planePoint, CellCert.CellAnalysis.cylPoint, unitVector, PiLp.add_apply,
      PiLp.smul_apply, PiLp.single_apply]
  rw [eq]
  fun_prop

private theorem rowDifference_continuous {F : GivenShapeEntry k} (act : ActuatorModes D F)
    (s : Sampler D) (K : Fin D.mesh.count) (ι : ℤ × ℤ) (i : Fin k) (c : Fin 3) :
    Continuous (fun p => rowActuatorDifference s K ι i p c) := by
  simp_rw [rowActuatorDifference_eq]
  apply Continuous.sub
  · have h : Continuous (modeVel (labelHarmonic D.azimuthOrder ι) (D.cert.actuator i) 0) :=
      continuous_iff_continuousAt.mpr fun y => (act.hasDerivative i ι y).continuousAt
    exact (continuous_apply c).comp (h.comp continuous_planePoint)
  · apply cellPoly_continuous

theorem RowActuatorChecks.error {A : AssemblyEntry D R} {F : GivenShapeEntry k} {s : Sampler D}
    {a : RowEnvelopeViews A degree P} {w : Tensor P} (h : RowActuatorChecks A s a w)
    (act : ActuatorModes D F) (mesh : IsCellMesh D.mesh) (model : ActuatorQuadratureMatches A) :
    ∀ K, ∑ ι ∈ (A.blocks K).actuatorRows, ∫ p in (D.mesh.box K).rect, p.1 * ∑ i, ∑ c : Fin 3,
      ‖labelVel D.azimuthOrder ι (D.cert.actuator i) p c -
        labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (i : ℕ)) p c‖ ^ 2 ≤ (A.blocks K).actuatorErr := by
  intro K
  rw [actuator_loss_eq_polynomial model K]
  simp_rw [← rowActuatorDifference_eq s]
  apply le_trans _ (sub_nonneg.mp (h.budget.nonneg K))
  rw [show (∑ ι : (A.blocks K).actuatorRows, ∑ i, actuatorEnvelopeMoment (D.mesh.box K)
    (rowEnvelopePoly a w K ι i)) = ∑ ι ∈ (A.blocks K).actuatorRows.attach, ∑ i,
      actuatorEnvelopeMoment (D.mesh.box K) (rowEnvelopePoly a w K ι i) from rfl]
  rw [← Finset.sum_attach (A.blocks K).actuatorRows]
  apply Finset.sum_le_sum
  intro ι _
  let box := D.mesh.box K
  let E (i : Fin k) := rowEnvelopePoly a w K ι i
  have hc (i : Fin k) : Continuous (fun p : ℝ × ℝ => p.1 * cnormSq (rowActuatorDifference s K ι i p)) := by
    apply continuous_fst.mul
    change Continuous (fun p : ℝ × ℝ => ∑ c : Fin 3, ‖rowActuatorDifference s K ι i p c‖ ^ 2)
    exact continuous_finsetSum Finset.univ fun c _ => (rowDifference_continuous act s K ι i c).norm.pow 2
  have he (i : Fin k) : Continuous (fun p : ℝ × ℝ => p.1 * ‖(E i).eval box p‖ ^ 2) := by
    exact continuous_fst.mul ((cellPoly_continuous box (E i)).norm.pow 2)
  change (∫ p in box.rect, p.1 * ∑ i, cnormSq (rowActuatorDifference s K ι i p)) ≤
    ∑ i, actuatorEnvelopeMoment box (E i)
  simp only [Finset.mul_sum]
  have sumInt : (∫ p in box.rect, ∑ i, p.1 * cnormSq (rowActuatorDifference s K ι i p)) =
      ∑ i, ∫ p in box.rect, p.1 * cnormSq (rowActuatorDifference s K ι i p) :=
    integral_finsetSum Finset.univ (fun i _ =>
      (hc i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  rw [sumInt]
  apply Finset.sum_le_sum
  intro i _
  rw [envelopeEnergy_eq box (mesh.box_valid K)]
  apply setIntegral_mono_on
    ((hc i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    ((he i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    (measurableSet_Icc.prod measurableSet_Icc)
  intro p hp
  have bound : Real.sqrt (cnormSq (rowActuatorDifference s K ι i p)) ≤ ‖(E i).eval box p‖ := by
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε hε
    have hv := h.point K ι i p hp ε hε
    rw [WeightEnclosure.amplitudeRows_eval] at hv
    exact hv.1 (fun x => x.elim0)
  have bs := pow_le_pow_left₀ (Real.sqrt_nonneg _) bound 2
  have nn : 0 ≤ cnormSq (rowActuatorDifference s K ι i p) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt nn] at bs
  exact mul_le_mul_of_nonneg_left bs ((mesh.box_valid K).r_order.1.trans hp.1.1)

theorem RowActuatorChecks.off_rows {A : AssemblyEntry D R} {s : Sampler D}
    {a : RowEnvelopeViews A degree P} {w : Tensor P} (h : RowActuatorChecks A s a w)
    (model : ActuatorQuadratureMatches A) (K : Fin D.mesh.count)
    (j : Fin (A.blocks K).rowCount) (hj : (A.blocks K).rowLabel j ∉ (A.blocks K).actuatorRows) (i : Fin k) :
    actuatorRow D K ((A.blocks K).rowLabel j) (rowTestPoly D K (A.blocks K) j) (D.cert.actuator i) =
      actuatorRow D K ((A.blocks K).rowLabel j) (rowTestPoly D K (A.blocks K) j)
        ((A.blocks K).actuatorModel (i : ℕ)) := by
  let ι := (A.blocks K).rowLabel j
  unfold actuatorRow
  apply integral_congr_ae
  have hm := ae_all_iff.2 (model K i ι)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc), hm] with p hp hmod
  have eq (c : Fin 3) : labelVel D.azimuthOrder ι (D.cert.actuator i) p c =
      labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (i : ℕ)) p c := by
    have zero := (h.offRows K j hj i p hp).at 0 c
    change rowActuatorDifference s K ι i p c = 0 at zero
    rw [rowActuatorDifference_eq, ← hmod c] at zero
    exact sub_eq_zero.mp zero
  change (p.1 : ℂ) * (∑ c : Fin 3, labelVel D.azimuthOrder ι (D.cert.actuator i) p c *
      starRingEnd ℂ ((rowTestPoly D K (A.blocks K) j c).eval (D.mesh.box K) p)) =
    (p.1 : ℂ) * (∑ c : Fin 3, labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (i : ℕ)) p c *
      starRingEnd ℂ ((rowTestPoly D K (A.blocks K) j c).eval (D.mesh.box K) p))
  simp_rw [eq]

end
end AlpogeBuckmaster.Translation.AssemblyRows
