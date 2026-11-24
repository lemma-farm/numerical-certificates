import Translation.OffsetEnclosureFields
import Translation.PressureTensorShift

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation MeasureTheory
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private shiftWitness from Translation.OffsetEnclosureFields
open private zeroPressureParameter from Certificate.OffsetEnclosureFields
noncomputable section

private theorem coefficientPressureJet_eval (s : Layout n) (w : Tensor (ReductionCandidate.Data s))
    (a : Fin (count s+1)) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) :
    (pressureCoefficientJet s a).eval (fieldInput s w q t y) =
      (PressureShape.evaluateShiftPressureField (shiftLayout s) s.pressure a).eval
        (PressureShape.shiftPressureInputs (shiftLayout s)
          (InstantiationCandidate.shiftTable s (ReductionCandidate.core s w))
          (InstantiationCandidate.pressureData s (ReductionCandidate.core s w)) 0 t y) := by
  unfold pressureCoefficientJet
  rw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval, pressureInputs_eval]
  rfl

private theorem shiftWitness_data (s : Layout n) (m : ℕ) (w : (candidate s m).witness) :
    (shiftWitness s m w).val = InstantiationCandidate.shiftTable s (ReductionCandidate.core s (baseData s m w.val)) := rfl

/-- The packed moving pressure jet gives the canonical derivatives of the
pressure in the shared reduction candidate almost everywhere in space. -/
theorem ae_pressureJet_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (q : Fin (count s) → ℝ) (t : ℝ) :
    let b := baseData s m w.val
    let Pr := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    let p := Pr.pressure (profile s b) q
    ∀ᵐ y : Space ∂volume,
      (pressureJet s).eval (fieldInput s b q t y) =
        PressureShape.valueResult (p t y) (deriv (fun τ => p τ y) t)
          (fun j => fderiv ℝ (p t) y (unitVector (j 0))) := by
  intro b Pr p
  let v := shiftWitness s m w
  let pData := InstantiationCandidate.pressureData s (ReductionCandidate.core s b)
  have h := PressureShape.ae_evaluateShiftPressure_eq (shiftLayout s) s.pressure v pData q t
  have hv : v.val = InstantiationCandidate.shiftTable s (ReductionCandidate.core s b) :=
    shiftWitness_data s m w
  dsimp only at h
  rw [hv] at h
  filter_upwards [h] with y hy
  rw [pressureJet_eval]
  dsimp only [p, Pr]
  erw [profile_eq]
  exact hy

theorem ae_pressure_differentiableAt (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (q : Fin (count s) → ℝ) (t : ℝ) :
    let b := baseData s m w.val
    let Pr := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    ∀ᵐ y : Space ∂volume, DifferentiableAt ℝ (Pr.pressure (profile s b) q t) y := by
  intro b Pr
  let v := shiftWitness s m w
  let p := InstantiationCandidate.pressureData s (ReductionCandidate.core s b)
  have h := PressureShape.ae_shiftPressure_differentiableAt (shiftLayout s) s.pressure v p q t
  have hv : v.val = InstantiationCandidate.shiftTable s (ReductionCandidate.core s b) :=
    shiftWitness_data s m w
  rw [hv] at h
  rw [profile_eq]
  exact h

/-- The pressure used in a fixed centre or tangent coefficient comes from its
individual packed field, with the same stationary phase as the paper term. -/
theorem ae_pressureCoefficientJet_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (a : Fin (count s+1)) (q : Fin (count s) → ℝ) (t : ℝ) :
    let b := baseData s m w.val
    let pData := InstantiationCandidate.pressureData s (ReductionCandidate.core s b)
    let P := (profile s b).params
    let p := shapePressure P (PressureShape.fieldData (s.pressure.field a) (s.pressure.offset a) pData)
    ∀ᵐ y : Space ∂volume,
      (pressureCoefficientJet s a).eval (fieldInput s b q t y) =
        PressureShape.valueResult (p t y) (deriv (fun τ => p τ y) t)
          (fun j => fderiv ℝ (p t) y (unitVector (j 0))) := by
  intro b pData P p
  let v := shiftWitness s m w
  have h := PressureShape.ae_evaluateShiftPressureField_eq (shiftLayout s) s.pressure v pData a t
  have hv : v.val = InstantiationCandidate.shiftTable s (ReductionCandidate.core s b) :=
    shiftWitness_data s m w
  dsimp only at h
  rw [hv] at h
  filter_upwards [h] with y hy
  rw [coefficientPressureJet_eval]
  dsimp only [p, P]
  rw [profile_eq]
  exact hy

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
