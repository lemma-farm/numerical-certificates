import Translation.OffsetEnclosureDefectPrograms
import Translation.OffsetEnclosureEntry

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open NumericalCertificates RealNode Breakdown
open Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open ShiftEnclosure (vectorTensor)
open private centreArgs from Certificate.OffsetEnclosurePrograms
open private two from Translation.OffsetEnclosureQuadratic
noncomputable section

attribute [local irreducible] DefectFields.centre baseData profile actuatorModel actuators velocityTimeJet pressureJet

private theorem centreArgs_eval (s : Layout n) (b : Tensor (ReductionCandidate.Data s))
    (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) (J : SpatialJet s)
    (f : Tensor R0) (l : Tensor (Vec (count s))) (A : Tensor (Mat (count s) 3))
    (w dt : Tensor (Vec 3)) (G : Tensor DefectFields.J3) (H : Tensor DefectFields.H3)
    (p dp : Tensor R0) (dP : Tensor (Vec 3))
    (hf : (frequencyAt s).eval (fieldInput s b q t y) = .cons f .nil)
    (hl : (multiplierAt s).eval (fieldInput s b q t y) = .cons l .nil)
    (hA : (actuators s).eval (fieldInput s b q t y) = .cons A .nil)
    (hW : (velocityTimeJet s).eval (fieldInput s b q t y) = .cons w (.cons dt .nil))
    (hJ : J.eval (fieldInput s b q t y) = .cons G (.cons H .nil))
    (hp : (pressureJet s).eval (fieldInput s b q t y) = .cons p (.cons dp (.cons dP .nil))) :
    (centreArgs s (frequencyAt s) (multiplierAt s) (velocityTimeJet s) J (pressureJet s)).eval
      (fieldInput s b q t y) = .cons f (.cons l (.cons A (.cons (vectorTensor y)
        (.cons w (.cons dt (.cons G (.cons H (.cons dP .nil)))))))) := by
  unfold centreArgs
  simp only [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, hf, hl, hA, hW, hJ, hp]
  rfl

set_option maxHeartbeats 850000 in
private theorem movingArguments_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (O : OffsetExpansionEntry (count s)) (agree : Agrees)
    (J : SpatialJet s) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space) (p : ℝ → Space → ℝ)
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (hJ : JacobianAt s q t y (baseData s m w.val) J ((profile s (baseData s m w.val)).field q))
    (hH : HessianAt s q t y (baseData s m w.val) J H) :
    let b := baseData s m w.val
    let c := linkedOffset s b O
    (pressureJet s).eval (fieldInput s b q t y) =
      PressureShape.valueResult (p t y) (deriv (fun τ => p τ y) t)
        (fun u => fderiv ℝ (p t) y (unitVector (u 0))) →
    (centreArgs s (frequencyAt s) (multiplierAt s) (velocityTimeJet s) J (pressureJet s)).eval
        (fieldInput s b q t y) =
      DefectFields.centreInput (c.freqCentre + ∑ i, q i * c.freqTangent i)
        (fun j => c.multCentre j + ∑ i, q i * c.multTangent i j) (actuatorModel s b) ((profile s b).field q) H p t y := by
  intro b c hp
  let u := (profile s b).field q
  let G : Tensor DefectFields.J3 := fun i => DefectFields.jacobian u t y (i 0) (i 1)
  let HH : Tensor DefectFields.H3 := fun i => DefectFields.hessian (H t y) (i 0) (i 1) (i 2)
  have J_eq : J.eval (fieldInput s b q t y) = .cons G (.cons HH .nil) :=
    (two _).trans (congrArg₂ (fun g h => Tuple.cons g (.cons h .nil)) hJ hH)
  exact centreArgs_eval s b q t y J (scalar (c.freqCentre + ∑ i, q i * c.freqTangent i))
    (fun j => c.multCentre (j 0) + ∑ i, q i * c.multTangent i (j 0))
    (fun i => actuatorModel s b (i 0) t y (i 1)) (vectorTensor (u t y)) (vectorTensor (timeDeriv u t y))
    G HH (scalar (p t y)) (scalar (deriv (fun τ => p τ y) t)) (fun i => fderiv ℝ (p t) y (unitVector (i 0)))
    (frequencyAt_eq s b q t y) (multiplierAt_eq s b q t y) (actuators_eval s m w agree q t y)
    (velocityTimeJet_eq s m w agree q t y) J_eq hp

set_option maxHeartbeats 700000 in
theorem movingDefect_eq (s : Layout n) (m : ℕ) (w : (candidate s m).witness)
    (O : OffsetExpansionEntry (count s)) (D : ExtendedCertificateData (count s)) (agree : Agrees)
    (hAct : D.actuator = actuatorModel s (baseData s m w.val))
    (hVel : D.profile = (profile s (baseData s m w.val)).field)
    (J : SpatialJet s) (q : Fin (count s) → ℝ) (t : ℝ) (y : Space)
    (hW : DifferentiableAt ℝ (D.profile q t) y)
    (hJ : JacobianAt s q t y (baseData s m w.val) J (D.profile q))
    (hH : HessianAt s q t y (baseData s m w.val) J (D.profileSecondDeriv q)) :
    let b := baseData s m w.val
    let R := profile s b
    let P := InstantiationCandidate.decodePressure s (ReductionCandidate.core s b)
    let p := P.pressure R q
    DifferentiableAt ℝ (p t) y →
    D.pressureGrad q t y = gradient (fun z => p t z - ‖D.profile q t z‖ ^ 2 / 2) y →
    (pressureJet s).eval (fieldInput s b q t y) =
      PressureShape.valueResult (p t y) (deriv (fun τ => p τ y) t)
        (fun u => fderiv ℝ (p t) y (unitVector (u 0))) →
    DefectFields.asSpace (((movingDefect s J).eval (fieldInput s b q t y)).get .here) =
      (Offset.withOffsetData D (linkedOffset s b O)).defect q t y := by
  intro b R P p dp hP hp
  let d := Offset.withOffsetData D (linkedOffset s b O)
  let c := linkedOffset s b O
  have matched : JacobianAt s q t y b J (R.field q) := by
    rw [hVel] at hJ
    exact hJ
  have args := movingArguments_eq s m w O agree J q t y p (D.profileSecondDeriv q) matched hH hp
  have input : DefectFields.centreInput (1 / d.period q) (d.multiplier q) D.actuator
      (D.profile q) (D.profileSecondDeriv q) p t y =
      DefectFields.centreInput (c.freqCentre + ∑ i, q i * c.freqTangent i)
        (fun j => c.multCentre j + ∑ i, q i * c.multTangent i j) (actuatorModel s b)
        (R.field q) (D.profileSecondDeriv q) p t y := by
    have m_eq : d.multiplier q = fun j => c.multCentre j + ∑ i, q i * c.multTangent i j :=
      funext (Offset.multiplier_eq D (linkedOffset s b O) q)
    rw [show 1 / d.period q = _ from Offset.period_eq D (linkedOffset s b O) q, m_eq, hAct, hVel]
  unfold movingDefect
  rw [TensorMap.pipeMaps_eval, args, ← input]
  exact defect_at_parameter d q p t y hW dp hP

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
