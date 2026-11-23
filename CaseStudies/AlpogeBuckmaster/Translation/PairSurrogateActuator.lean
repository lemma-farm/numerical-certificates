import Certificate.PairSurrogate
import Translation.FourierReferenceSecant
import Translation.AssemblyGammaProfiles
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates RealNode ComplexNode
open WeightEnclosure (flattenGrad)
open Breakdown Breakdown.CertCell AssemblyGamma FourierReference
open Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak
open scoped Topology
open MeasureTheory Filter
open private amp_le_of_increment from Translation.FourierReferenceSecant
open private cnormSq_flattenGrad from Translation.WeightEnclosureAdmissible
noncomputable section

variable {D : CellLayerData k C nE nM}

/-- The actuator itself is the decoded shape, with exact modal formulas and
first derivatives at the points sampled by the secants. -/
structure ActuatorModes (D : CellLayerData k C nE nM) (F : GivenShapeEntry k) : Prop where
  field : ∀ i, D.cert.actuator i = shapeInfoField (F.actuatorParams i) (F.actuators i)
  modes : ∀ i, ExactModes (F.actuatorParams i) (F.actuators i)
  regular : ∀ i, DifferentiableKeys (F.actuatorParams i) (F.actuators i)

theorem ActuatorModes.of_support {F : GivenShapeEntry k} {H : ℝ}
    (support : ActuatorSupportFacts D F H) (modes : ∀ i, ExactModes (F.actuatorParams i) (F.actuators i))
    (regular : ∀ i, DifferentiableKeys (F.actuatorParams i) (F.actuators i)) :
    ActuatorModes D F :=
  ⟨support.actuator_eq, modes, regular⟩

def ActuatorModes.modalDerivative (D : CellLayerData k C nE nM) (F : GivenShapeEntry k)
    (i : Fin k) (ι : Label) (y : Space) : Space →L[ℝ] (Fin 3 → ℂ) :=
  ∑ κ ∈ matchingKeys (F.actuatorParams i).azimuthOrder (F.actuators i) (labelHarmonic D.azimuthOrder ι),
    fderiv ℝ (keyVector (F.actuatorParams i) κ ((F.actuators i).amp κ) 0) y

theorem ActuatorModes.hasDerivative {F : GivenShapeEntry k} (h : ActuatorModes D F)
    (i : Fin k) (ι : Label) (y : Space) :
    HasFDerivAt (modeVel (labelHarmonic D.azimuthOrder ι) (D.cert.actuator i) 0)
      (ActuatorModes.modalDerivative D F i ι y) y := by
  rw [h.field i]
  have eq := funext ((h.modes i).velocity (labelHarmonic D.azimuthOrder ι) 0)
  rw [eq]
  refine HasFDerivAt.fun_sum ?_
  intro κ hκ
  exact (h.regular i κ (Finset.mem_filter.mp hκ).1 0 y).hasFDerivAt

theorem ActuatorModes.gradient_eq {F : GivenShapeEntry k} (h : ActuatorModes D F)
    (i : Fin k) (ι : Label) (p : ℝ × ℝ) (c : Grad) :
    CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p =
      ActuatorModes.modalDerivative D F i ι (planePoint p) (unitVector c.2) c.1 := by
  unfold CellCalculus.gradAt labelGrad ActuatorModes.modalDerivative
  rw [h.field i, (h.modes i).gradient]
  simp only [sum_apply, Finset.sum_apply]

theorem ActuatorModes.gradient_measurable {F : GivenShapeEntry k} (h : ActuatorModes D F)
    (i : Fin k) (ι : Label) (c : Grad) :
    Measurable (fun p => CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p) := by
  simp_rw [h.gradient_eq i ι, ActuatorModes.modalDerivative, sum_apply, Finset.sum_apply]
  apply Finset.measurable_sum
  intro κ _
  have plane : Continuous planePoint := by
    have eq (p : ℝ × ℝ) : planePoint p = p.1 • unitVector 0 + p.2 • unitVector 2 := by
      ext j
      fin_cases j <;> norm_num [planePoint, CellCert.CellAnalysis.cylPoint, unitVector, PiLp.add_apply,
        PiLp.smul_apply, PiLp.single_apply]
    rw [show planePoint = _ from funext eq]
    fun_prop
  exact ((measurable_pi_apply c.1).comp
    (measurable_fderiv_apply_const ℝ _ (unitVector c.2))).comp plane.measurable

/-- A map for the velocity modes of each actuator, including the saved
finite tensor it evaluates. -/
structure Sampler (D : CellLayerData k C nE nM) where
  payload : Fin k → TensorTy
  data : ∀ i, Tensor (payload i)
  velocity : ∀ i, Label → TensorMap [payload i, R0, Vec 3] [CVec 3]
  readVelocity : ∀ i ι y, (velocity i ι).eval (velocityInputs (data i) 0 y) =
    .cons (fun o => modeVel (labelHarmonic D.azimuthOrder ι) (D.cert.actuator i) 0 y (o 0)) .nil

def Sampler.secant (s : Sampler D) (i : Fin k) (ι : Label) (p : ℝ × ℝ) (h : ℝ) :
    Fin 9 → ℂ :=
  fun j => ((gradientIncrementMap (s.velocity i ι)).eval
    (incrementInputs (s.data i) 0 (planePoint p) h)).get .here (vecCoord j)

theorem Sampler.secant_eq (s : Sampler D) (i : Fin k) (ι : Label) (p : ℝ × ℝ) (h : ℝ) :
    s.secant i ι p h = flattenGrad
      (increment (modeVel (labelHarmonic D.azimuthOrder ι) (D.cert.actuator i) 0) (planePoint p) h) := by
  funext j
  unfold Sampler.secant
  rw [gradientIncrementMap_eval _ _ _ _ _ _ (s.readVelocity i ι)]
  rfl

/-- A finite upper envelope can vary across a cell. Off slack, choosing the
zero envelope forces every checked gradient coordinate to agree exactly. -/
def SecantChecks (s : Sampler D) (P : Profiles D degree) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (E : Poly) (radius curvature : ℝ) : Prop :=
  ∀ p ∈ (D.mesh.box K).rect, ∀ h ∈ Set.Ioo (0 : ℝ) radius, ∀ ε > 0,
    let target := flattenGrad (fun c => P.decode K (.inl i) ι p c.1 c.2)
    secantResidual.Mem (fun o => s.secant i ι p h (o 0) - (h : ℂ) * target (o 0))
      (.cons (fun _ => ‖atPoint p E‖) (.cons (fun _ => h) (.cons (fun _ => curvature)
        (.cons (fun _ => ε) .nil))))

private theorem secantResidual_mem (u : Fin 9 → ℂ) (b h curvature ε : ℝ) :
    secantResidual.Mem (fun o => u (o 0))
      (.cons (fun _ => b) (.cons (fun _ => h) (.cons (fun _ => curvature)
        (.cons (fun _ => ε) .nil)))) ↔
      0 < h*(b+h*curvature)-Real.sqrt (cnormSq u)+ε := by
  unfold secantResidual
  exact secantAmplitudeCheck_mem _ _ _ u b h curvature ε rfl

/-- The positive-step residual bounds the true gradient error, by taking the
one-sided derivative limit of the certified velocity-mode evaluator. -/
theorem SecantChecks.bounds {F : GivenShapeEntry k} (act : ActuatorModes D F)
    (s : Sampler D) (P : Profiles D degree) (K : Fin D.mesh.count)
    (i : Fin k) (ι : Label) (E : Poly) {radius curvature : ℝ}
    (hr : 0 < radius) (checks : SecantChecks s P K i ι E radius curvature)
    (p : ℝ × ℝ) (hp : p ∈ (D.mesh.box K).rect) :
    Real.sqrt (cnormSq (fun c : Grad =>
      CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p -
        P.decode K (.inl i) ι p c.1 c.2)) ≤ ‖atPoint p E‖ := by
  let f := modeVel (labelHarmonic D.azimuthOrder ι) (D.cert.actuator i) 0
  let y := planePoint p
  let target (c : Grad) := P.decode K (.inl i) ι p c.1 c.2
  let deriv := ActuatorModes.modalDerivative D F i ι y
  let A (c : Grad) := deriv (unitVector c.2) c.1
  have tend (c : Grad) : Tendsto (fun h => coordinateSecant f y h c - target c)
      (𝓝[>] (0 : ℝ)) (𝓝 (A c - target c)) :=
    (tendsto_coordinateSecant _ _ _ (act.hasDerivative i ι y) c).sub tendsto_const_nhds
  have grad (c : Grad) :
      CellCalculus.gradAt D.azimuthOrder ι (gradField (D.cert.actuator i)) c.1 c.2 p = A c :=
    act.gradient_eq i ι p c
  simp only [grad]
  apply le_of_secantBounds hr (amplitude_tendsto tend)
  intro h hh
  let u (j : Fin 9) := s.secant i ι p h j - (h : ℂ) * flattenGrad target j
  have scale : h⁻¹ • u = flattenGrad (fun c => coordinateSecant f y h c - target c) := by
    funext j
    have hz : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.1.ne'
    simp only [u, Sampler.secant_eq, flattenGrad, coordinateSecant, Pi.smul_apply, Complex.real_smul,
      f, y, Function.comp_apply, Complex.ofReal_inv, mul_sub, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
  rw [← cnormSq_flattenGrad, ← scale]
  apply amp_le_of_increment u hh.1
  intro ε hε
  exact (secantResidual_mem u _ _ _ _).1 (checks p hp h hh ε hε)

end
end AlpogeBuckmaster.Translation.PairSurrogate
