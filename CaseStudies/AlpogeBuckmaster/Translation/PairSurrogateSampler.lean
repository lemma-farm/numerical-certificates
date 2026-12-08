import Translation.PairSurrogateActuator
import Translation.ActuatorSupport
import Translation.FourierReferenceTensor

namespace AlpogeBuckmaster.Translation.PairSurrogate

open NumericalCertificates RealNode ComplexNode
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation
open FourierReference ProfileField
open TensorMap
noncomputable section

variable {D : CellLayerData k C nE nM}

private def zeroQuery (c : Chart) (rs : List Member) :
    TensorMap [ProfileField.Data c rs, R0, Vec 3] [ProfileField.Data c rs, Vec c.parameters, R0, Vec 3] :=
  tensorMap [w,σ,y] =>
    letTensor q : Vec c.parameters := ∑ᵀ (j) over [] => 0;
    yieldTensors [w,q,σ,y]

/-- Evaluate one labelled mode from the same compact actuator data, at the
unmoved parameter value. -/
def actuatorModeMap (c : Chart) (rs : List Member) (ξ : ℤ × ℤ) :
    TensorMap [ProfileField.Data c rs, R0, Vec 3] [CVec 3] :=
  (zeroQuery c rs).pipeMaps (velocityMap c rs ξ)

private theorem zeroQuery_eval (c : Chart) (rs : List Member) (w : Tensor (ProfileField.Data c rs))
    (σ : ℝ) (y : Space) :
    (zeroQuery c rs).eval (velocityInputs w σ y) =
      .cons w (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))) := by
  rfl

/-- Recover the true velocity-mode sampler from certified actuator families.
The exact Fourier, conjugation and reflection formulas are the same ones used
by the finite reference evaluation. -/
def Sampler.ofFamilies (D : CellLayerData k C nE nM) (c : Fin k → Chart) (rs : Fin k → List Member)
    (w : ∀ i, (ProfileField.certificate (c i) (rs i)).witness)
    (field : ∀ i, D.cert.actuator i = shapeInfoField
      (shapeParams (c i) (rs i) (w i).val) (givenJets (c i) (rs i) (w i).val).model)
    (modes : ∀ i, VelocityFormula (shapeParams (c i) (rs i) (w i).val)
      (givenJets (c i) (rs i) (w i).val).model)
    (neg : ∀ i, ConjugateKeys (shapeParams (c i) (rs i) (w i).val)
      (givenJets (c i) (rs i) (w i).val).model)
    (flip : ∀ i, FlipKeys (shapeParams (c i) (rs i) (w i).val)
      (givenJets (c i) (rs i) (w i).val).model) : Sampler D where
  payload i := ProfileField.Data (c i) (rs i)
  data i := (w i).val
  velocity i ι := actuatorModeMap (c i) (rs i) (labelHarmonic D.azimuthOrder ι)
  readVelocity i ι y := by
    let ξ := labelHarmonic D.azimuthOrder ι
    have base : movedShapeParams (c i) (rs i) (w i).val (fun _ => 0) =
        shapeParams (c i) (rs i) (w i).val := by
      simp [movedShapeParams, movedParams, phaseRate, shapeParams]
    have value (a : Fin 3) := velocityMap_modeVel (c i) (rs i) (w i) (fun _ => 0) ξ 0 y a
    simp only [base] at value
    simp only [actuatorModeMap, TensorMap.pipeMaps_eval, zeroQuery_eval, field i]
    generalize (velocityMap (c i) (rs i) ξ).eval _ = u at value ⊢
    cases u with | cons u tail =>
    cases tail
    congr 1
    funext o
    have eq : vecCoord (o 0) = o := by
      funext j
      refine Fin.cases rfl (fun t => Fin.elim0 t) j
    simpa only [Tuple.get, eq] using value (o 0) (modes i) (neg i) (flip i)

/-- The compact actuator subcertificate supplies the exact same field tensor
for the support proof and the modal secants. -/
def samplerOfActuatorSupport (L : ActuatorSupport.Layout data n k)
    (w : (ActuatorSupport.certificate L).witness) (D : CellLayerData k C nE nM)
    (F : GivenShapeEntry k)
    (modes : ∀ i, VelocityFormula ((ActuatorSupport.shapeEntry L w.val F).actuatorParams i)
      ((ActuatorSupport.shapeEntry L w.val F).actuators i))
    (neg : ∀ i, ConjugateKeys ((ActuatorSupport.shapeEntry L w.val F).actuatorParams i)
      ((ActuatorSupport.shapeEntry L w.val F).actuators i))
    (flip : ∀ i, FlipKeys ((ActuatorSupport.shapeEntry L w.val F).actuatorParams i)
      ((ActuatorSupport.shapeEntry L w.val F).actuators i)) :
    Sampler (ActuatorSupport.withActuators L w.val D F) :=
  Sampler.ofFamilies _ L.chart (fun i => (L.members i).map CompactMember.rep)
    (fun i => compactField_base _ _ _ (ActuatorSupport.fieldWitness L w i))
    (fun _ => rfl) modes neg flip

/-- The same actuator evaluator is valid after installing unrelated cell
data, as long as the chart order and actuator fields agree. -/
def Sampler.ofPhysicalEq {Q : CellLayerData k C nE nM} (s : Sampler D)
    (order : Q.azimuthOrder = D.azimuthOrder) (field : ∀ i, Q.cert.actuator i = D.cert.actuator i) :
    Sampler Q where
  payload := s.payload
  data := s.data
  velocity := s.velocity
  readVelocity i ι y := by
    rw [order, field i]
    exact s.readVelocity i ι y

theorem ActuatorModes.ofPhysicalEq {F : GivenShapeEntry k} {Q : CellLayerData k C nE nM}
    (h : ActuatorModes D F) (field : ∀ i, Q.cert.actuator i = D.cert.actuator i) :
    ActuatorModes Q F :=
  ⟨fun i => (field i).trans (h.field i), h.modes, h.regular⟩

end
end AlpogeBuckmaster.Translation.PairSurrogate
