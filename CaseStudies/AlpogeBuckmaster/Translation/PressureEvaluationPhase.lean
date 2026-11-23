import Translation.DecodedProfile
import Translation.PressureEvaluation
import Translation.StepPhaseDerivative

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open scoped Topology
noncomputable section

/-- The fixed radial phase is differentiable at every nonnegative squared radius. -/
theorem radialPhase_differentiableAt (P : ShapeParams) (hP : IsShapeParams P) {s : ℝ}
    (hs : 0 ≤ s) : DifferentiableAt ℝ P.radialPhase s := by
  obtain ⟨δ,hδ,h⟩ := hP.phase.smooth
  have near : Set.Ioi (-δ) ∈ 𝓝 s := Ioi_mem_nhds (by linarith)
  exact (h.contDiffAt near).differentiableAt (by norm_num)

private abbrev stepWidth (c : ProfileField.Chart) :=
  (StepPhase.Data c.stepCells c.stepDegree).shape.head!

/-- The ordinary derivative reads the two logarithmic phase coefficients
and adds the rate pairing times the current step value. -/
def movedRadialPhaseDerivative (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) (q : Tensor (Vec c.parameters)) (s : ℝ) : ℝ :=
  let L := (ProfileField.shapeParams c rs w).chartLength
  let r := Real.sqrt s
  let S := StepPhase.decode c.stepCells c.stepDegree (ProfileField.stepData c rs w)
  let a := ShiftEnclosure.packedEntry w 0 (stepWidth c)
  let b := ShiftEnclosure.packedEntry w 0 (stepWidth c+1)
  let rate := phaseRate (ProfileField.decodedPhaseRate c rs w) (fun i => q (vecCoord i))
  a / (b+s) + rate * (S.eval (r/(r+L))/r*(1/(2*r)))

theorem movedRadialPhase_hasDerivAt (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (q : Tensor (Vec c.parameters)) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt (ProfileField.movedShapeParams c rs w.val q).radialPhase
      (movedRadialPhaseDerivative c rs w.val q s) s := by
  have denom := ProfileField.denominator_pos c rs w
  have base := ProfileField.logPhase_hasDerivAt (s := s) (A := ShiftEnclosure.packedEntry w.val 0 (stepWidth c))
    denom (by linarith)
  have step := StepPhase.stepPhase_hasDerivAt (ProfileField.stepWitness c rs w) hs
  exact base.add (step.const_mul
    (phaseRate (ProfileField.decodedPhaseRate c rs w.val) (fun i => q (vecCoord i))))

theorem movedRadialPhase_differentiableAt (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : (ProfileField.certificate c rs).witness) (q : Tensor (Vec c.parameters)) {s : ℝ}
    (hs : 0 < s) : DifferentiableAt ℝ (ProfileField.movedShapeParams c rs w.val q).radialPhase s :=
  (movedRadialPhase_hasDerivAt c rs w q hs).differentiableAt

/-- The centre's packed phase header gives the actual slope of the phase
shared by the affine velocity and pressure fields. -/
theorem paramsAt_radialPhase_hasDerivAt (c : ProfileField.Chart) (f : ProfileField.FieldSpec)
    (fs : List ProfileField.FieldSpec) (arity : fs.length = c.parameters)
    (w : (ProfileField.affineCertificate c f fs arity).witness) (q : Fin c.parameters → ℝ) {s : ℝ}
    (hs : 0 < s) :
    HasDerivAt ((ProfileField.decodeAffine c f fs arity w.val).paramsAt q).radialPhase
      (movedRadialPhaseDerivative (f.chart c) f.members (ProfileField.centreData c f fs w.val)
        (fun i => q (i 0)) s) s := by
  let centre := ProfileField.centreWitness c f fs arity w
  exact movedRadialPhase_hasDerivAt (f.chart c) f.members centre (fun i => q (i 0)) hs

/-- The affine velocity header supplies the moved radial phase used by the
pressure family. It gives its derivative away from the origin. -/
theorem paramsAt_radialPhase_differentiableAt (c : ProfileField.Chart) (f : ProfileField.FieldSpec)
    (fs : List ProfileField.FieldSpec) (arity : fs.length = c.parameters)
    (w : (ProfileField.affineCertificate c f fs arity).witness) (q : Fin c.parameters → ℝ) {s : ℝ}
    (hs : 0 < s) :
    DifferentiableAt ℝ ((ProfileField.decodeAffine c f fs arity w.val).paramsAt q).radialPhase s :=
  (paramsAt_radialPhase_hasDerivAt c f fs arity w q hs).differentiableAt


/-- The shared shift witness already contains the pressure's moved profile
phase. No separate analytic phase hypothesis is needed for this payload. -/
theorem shiftProfile_radialPhase_differentiableAt (s : ShiftEnclosure.Layout)
    (w : (ShiftEnclosure.certificate s).witness) (q : Fin s.chart.parameters → ℝ)
    {z : ℝ} (hz : 0 < z) :
    DifferentiableAt ℝ ((ShiftEnclosure.decodeProfile s w.val).paramsAt q).radialPhase z :=
  paramsAt_radialPhase_differentiableAt s.chart s.centre s.tangents s.arity
    (ShiftEnclosure.familyWitness s w) q hz

end
end AlpogeBuckmaster.Translation.PressureShape
