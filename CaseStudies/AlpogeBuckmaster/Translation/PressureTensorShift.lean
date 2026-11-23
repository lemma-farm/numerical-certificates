import Certificate.PressureTensorShift
import Translation.PressureTensor

namespace AlpogeBuckmaster.Translation.PressureShape
open NumericalCertificates RealNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open ShiftEnclosure (vectorTensor)
open private space_ne_zero from Translation.PressureEvaluation
open MeasureTheory Filter
noncomputable section

private abbrev shiftCentre (s : ShiftEnclosure.Layout) (w : (ShiftEnclosure.certificate s).witness) :=
  ProfileField.centreWitness s.chart s.centre s.tangents s.arity (ShiftEnclosure.familyWitness s w)

def shiftPressureInputs (s : ShiftEnclosure.Layout) (w : Tensor (ShiftEnclosure.Data s))
    (p : Tensor (Vec m)) (q : Fin s.chart.parameters → ℝ) (σ : ℝ) (y : Space) :
    Tuple Tensor [ShiftEnclosure.Data s,Vec m,Vec s.chart.parameters,R0,Vec 3] :=
  .cons w (.cons p (.cons (fun j => q (j 0)) (.cons (fun _ => σ) (.cons (vectorTensor y) .nil))))

set_option maxHeartbeats 200000 in
private theorem shiftPressureInput_eval (s : ShiftEnclosure.Layout) (w : (ShiftEnclosure.certificate s).witness)
    (p : Tensor (Vec m)) (q : Fin s.chart.parameters → ℝ) (σ : ℝ) (y : Space) :
    (shiftPressureInput s).eval (shiftPressureInputs s w.val p q σ y) =
      pressureInputs (s.centre.chart s.chart) (shiftCentre s w).val p (fun j => q (j 0)) σ y := by
  rfl

/-- The shared shift prefix supplies the exact moved phase of the pressure
family at every parameter. The map returns canonical derivatives a.e. -/
theorem ae_evaluateShiftPressure_eq (s : ShiftEnclosure.Layout) (ps : Layout s.chart.parameters)
    (w : (ShiftEnclosure.certificate s).witness) (p : Tensor (Data ps))
    (q : Fin s.chart.parameters → ℝ) (σ : ℝ) :
    let R := ShiftEnclosure.decodeProfile s w.val
    let Pr := decode ps p
    ∀ᵐ y : Space ∂volume,
      (evaluateShiftPressure s ps).eval (shiftPressureInputs s w.val p q σ y) =
        valueResult (Pr.pressure R q σ y) (deriv (fun τ => Pr.pressure R q τ y) σ)
          (fun j => fderiv ℝ (Pr.pressure R q σ) y (unitVector (j 0))) := by
  intro R Pr
  filter_upwards [ae_evaluatePressure_eq (s.centre.chart s.chart) s.centre.members
    (shiftCentre s w) ps p R q σ rfl] with y hy
  unfold evaluateShiftPressure
  erw [TensorMap.pipeMaps_eval, shiftPressureInput_eval s w p q σ y]
  exact hy

/-- The actual affine pressure is differentiable at almost every spatial
point for the same packed shift witness. -/
theorem ae_shiftPressure_differentiableAt (s : ShiftEnclosure.Layout) (ps : Layout s.chart.parameters)
    (w : (ShiftEnclosure.certificate s).witness) (p : Tensor (Data ps))
    (q : Fin s.chart.parameters → ℝ) (σ : ℝ) :
    ∀ᵐ y : Space ∂volume, DifferentiableAt ℝ ((decode ps p).pressure (ShiftEnclosure.decodeProfile s w.val) q σ) y := by
  apply ae_pressure_differentiableAt _ _ q σ (ShiftEnclosure.decodeProfile_shapes s w).1.chartLength_pos
  filter_upwards [ae_offAxis] with y offAxis
  exact shiftProfile_radialPhase_differentiableAt s w q (pow_pos (norm_pos_iff.mpr (space_ne_zero offAxis)) 2)

private theorem moved_zero (c : ProfileField.Chart) (rs : List ProfileField.Member)
    (w : Tensor (ProfileField.Data c rs)) :
    ProfileField.movedShapeParams c rs w (fun _ => 0) = ProfileField.shapeParams c rs w := by
  simp [ProfileField.movedShapeParams, movedParams, phaseRate]

/-- Evaluating at zero parameter yields the fixed-phase pressure centre or
one individual tangent and its canonical derivatives. -/
theorem ae_evaluateShiftPressureField_eq (s : ShiftEnclosure.Layout) (ps : Layout s.chart.parameters)
    (w : (ShiftEnclosure.certificate s).witness) (p : Tensor (Data ps))
    (i : Fin (s.chart.parameters+1)) (σ : ℝ) :
    let R := ShiftEnclosure.decodeProfile s w.val
    let D := fieldData (ps.field i) (ps.offset i) p
    ∀ᵐ y : Space ∂volume,
      (evaluateShiftPressureField s ps i).eval (shiftPressureInputs s w.val p (fun _ => 0) σ y) =
        valueResult (shapePressure R.params D σ y) (deriv (fun τ => shapePressure R.params D τ y) σ)
          (fun j => fderiv ℝ (shapePressure R.params D σ) y (unitVector (j 0))) := by
  intro R D
  let c := s.centre.chart s.chart
  let v := shiftCentre s w
  have h := ae_pressureFieldAt_eq c s.centre.members v p (fun _ => 0) σ (ps.field i) (ps.offset i)
  dsimp only at h
  rw [moved_zero] at h
  filter_upwards [h] with y hy
  unfold evaluateShiftPressureField
  erw [TensorMap.pipeMaps_eval, shiftPressureInput_eval s w p (fun _ => 0) σ y]
  exact hy

end
end AlpogeBuckmaster.Translation.PressureShape
