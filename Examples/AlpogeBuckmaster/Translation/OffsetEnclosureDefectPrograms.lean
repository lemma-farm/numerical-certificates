import Translation.OffsetEnclosureQuadratic
import Translation.OffsetEnclosurePressure
import Translation.OffsetEnclosureActuators

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (packedEntry)
open MeasureTheory
open private centreArgs from Certificate.OffsetEnclosurePrograms
open private multiplierRow from Certificate.OffsetEnclosurePairs
open private two from Translation.OffsetEnclosureQuadratic
noncomputable section

attribute [local irreducible] DefectFields.centre DefectFields.linear baseData profile
  actuatorModel actuators centreVelocityJet tangentVelocityJet velocityTimeJet pressureCoefficientJet pressureJet

def HessianAt (s : Layout n) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (w : Tensor (ReductionCandidate.Data s)) (jet : SpatialJet s)
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space)) : Prop :=
  (jet.eval (fieldInput s w q t y)).get (.next .here) =
    fun u : Coord [3,3,3] => DefectFields.hessian (H t y) (u 0) (u 1) (u 2)

private theorem centreRow_fits (s : Layout n) : 0 + count s ≤ ReductionCandidate.linksWidth s := by
  change 0 + count s ≤ count s + count s * count s + count s * count s
  omega

private theorem tangentRow_fits (s : Layout n) (i : Fin (count s)) :
    count s + i.val * count s + count s ≤ ReductionCandidate.linksWidth s := by
  have bound := Nat.mul_le_mul_right (count s) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at bound
  change count s + i.val * count s + count s ≤ count s + count s * count s + count s * count s
  omega

set_option maxHeartbeats 1300000 in
theorem centreCoefficient_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (O : OffsetExpansionEntry (count s)) (D : CellLayerData (count s) C nE nM) (agree : Agrees)
    (hAct : D.cert.actuator = actuatorModel s (baseData s m w.val))
    (J : SpatialJet s) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (hW : DifferentiableAt ℝ (DefectFields.centreProfile (profile s (baseData s m w.val)) t) y)
    (hJ : JacobianAt s q t y (baseData s m w.val) J (DefectFields.centreProfile (profile s (baseData s m w.val))))
    (hH : let R := profile s (baseData s m w.val)
      HessianAt s q t y (baseData s m w.val) J (shapeHess (withOrigin R.params R.centreOrigin) R.centre)) :
    let b := baseData s m w.val
    let R := profile s b
    let P := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    let p := shapePressure R.params P.centre
    (pressureCoefficientJet s 0).eval (fieldInput s b q t y) =
       PressureShape.valueResult (p t y) (deriv (fun τ => p τ y) t)
         (fun u => fderiv ℝ (p t) y (unitVector (u 0))) →
    DefectFields.asSpace (((centreCoefficient s J).eval (fieldInput s b q t y)).get .here) =
      (linkedOffset s b O).centreCoefficient D R P t y := by
  intro b R P p hp
  unfold centreCoefficient
  rw [TensorMap.pipeMaps_eval]
  apply DefectFields.centreCoefficient_matches _ _ D P t y hW
  unfold centreArgs
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have vel := centreVelocityJet_eq s m w agree q t y
  have acts := actuators_eval s m w agree q t y
  dsimp only at vel hH acts
  rw [frequencyRow_eq, multiplierRow_eq s b 0 (centreRow_fits s), acts,
    vel, hp, two (J.eval (fieldInput s b q t y))]
  simp only [DefectFields.centreCoefficientInput, DefectFields.centreInput,
    DefectFields.centreArguments, PressureShape.valueResult, linkedOffset, AdjointLinks.withAffine,
    ShapeValues.frequencyCentre, AdjointLinks.multCentre, Nat.add_zero, hAct]
  change Tuple.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
    (.cons ((J.eval (fieldInput s b q t y)).get .here)
      (.cons ((J.eval (fieldInput s b q t y)).get (.next .here)) (.cons _ .nil)))))))) = _
  rw [show (J.eval (fieldInput s b q t y)).get .here = _ from hJ,
      show (J.eval (fieldInput s b q t y)).get (.next .here) = _ from hH]
  rfl

set_option maxHeartbeats 1500000 in
theorem linearCoefficient_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (O : OffsetExpansionEntry (count s)) (D : CellLayerData (count s) C nE nM) (agree : Agrees)
    (hAct : D.cert.actuator = actuatorModel s (baseData s m w.val))
    (i : Fin (count s)) (J K : SpatialJet s) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (hW : DifferentiableAt ℝ (DefectFields.centreProfile (profile s (baseData s m w.val)) t) y)
    (hWi : DifferentiableAt ℝ (DefectFields.tangentProfile (profile s (baseData s m w.val)) i t) y)
    (hJ : JacobianAt s q t y (baseData s m w.val) J (DefectFields.centreProfile (profile s (baseData s m w.val))))
    (hK : JacobianAt s q t y (baseData s m w.val) K (DefectFields.tangentProfile (profile s (baseData s m w.val)) i))
    (hH : let R := profile s (baseData s m w.val)
      HessianAt s q t y (baseData s m w.val) K (shapeHess (withOrigin R.params (R.tangentOrigin i)) (R.tangent i))) :
    let b := baseData s m w.val
    let R := profile s b
    let P := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    let p := shapePressure R.params (P.tangent i)
    (pressureCoefficientJet s i.succ).eval (fieldInput s b q t y) =
       PressureShape.valueResult (p t y) (deriv (fun τ => p τ y) t)
         (fun u => fderiv ℝ (p t) y (unitVector (u 0))) →
    DefectFields.asSpace (((linearCoefficient s i J K).eval (fieldInput s b q t y)).get .here) =
      (linkedOffset s b O).linearCoefficient D R P i t y := by
  intro b R P p hp
  unfold linearCoefficient
  rw [TensorMap.pipeMaps_eval]
  apply DefectFields.linearCoefficient_matches _ _ D P i t y hW hWi
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval]
  have vel := centreVelocityJet_eq s m w agree q t y
  have tangent := tangentVelocityJet_eq s m w i agree q t y
  have acts := actuators_eval s m w agree q t y
  dsimp only at vel tangent hH acts
  rw [frequencyRow_eq, frequencyRow_eq, multiplierRow_eq s b _ (tangentRow_fits s i),
    acts, vel, tangent, hp,
    two (J.eval (fieldInput s b q t y)), two (K.eval (fieldInput s b q t y))]
  simp only [DefectFields.linearCoefficientInput, DefectFields.linearInput, DefectFields.linearArguments,
    PressureShape.valueResult, linkedOffset, AdjointLinks.withAffine, ShapeValues.frequencyCentre,
    ShapeValues.frequencyTangent, AdjointLinks.multTangent, packedEntry, Nat.zero_add,
    Nat.add_zero, Nat.add_assoc, Nat.add_comm i.val 1, hAct]
  change Tuple.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _
    (.cons ((J.eval (fieldInput s b q t y)).get .here)
      (.cons ((K.eval (fieldInput s b q t y)).get .here)
        (.cons ((K.eval (fieldInput s b q t y)).get (.next .here)) (.cons _ .nil)))))))))))) = _
  rw [show (J.eval (fieldInput s b q t y)).get .here = _ from hJ,
      show (K.eval (fieldInput s b q t y)).get .here = _ from hK,
      show (K.eval (fieldInput s b q t y)).get (.next .here) = _ from hH]
  rfl

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
