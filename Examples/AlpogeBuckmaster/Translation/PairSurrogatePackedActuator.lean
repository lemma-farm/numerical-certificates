import Translation.PairSurrogatePackedLayout
import Translation.PairSurrogateNative

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode TensorMap FourierReference CellCalculusRecord
open Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

variable {P : TensorTy} {s : RowShift.Layout n} {l : FiniteLayout P s k}

def PackedLayout.actuatorWitness (a : PackedLayout l) (m : ℕ) (w : (a.certificate m).witness) :
    (ActuatorSupport.certificate a.actuators).witness := by
  refine ⟨w.val,?_⟩
  intro xs hx
  cases xs with
  | cons ε rest =>
    cases rest with
    | cons u rest =>
      cases rest with
      | cons v rest =>
        cases rest
        let o : Coord [] := fun j => Fin.elim0 j
        have eq (x : Tensor R0) : x = fun _ => x o := by
          funext c
          exact congrArg x (funext fun j => Fin.elim0 j)
        rw [eq ε, eq u, eq v] at hx ⊢
        have he : 0 < ε o := hx.1 o
        have fact := project (a.tests m) w a.actuatorCheck (by simp [PackedLayout.tests])
          (u o) (v o) (1/2) (ε o) (by norm_num) he
        unfold Region.Mem PackedLayout.actuatorCheck at fact
        rw [pipeMaps_eval] at fact
        exact fact

/-- The true Fourier formulas are the physical input. All arrays and the
compact-field witness are projected from the passing parent tensor. -/
structure PackedLayout.ModalFacts (a : PackedLayout l) (w : Tensor P) (F : GivenShapeEntry k) : Prop where
  modes : ∀ i, ExactModes ((ActuatorSupport.shapeEntry a.actuators w F).actuatorParams i)
    ((ActuatorSupport.shapeEntry a.actuators w F).actuators i)
  regular : ∀ i, DifferentiableKeys ((ActuatorSupport.shapeEntry a.actuators w F).actuatorParams i)
    ((ActuatorSupport.shapeEntry a.actuators w F).actuators i)
  conjugate : ∀ i, ConjugateKeys ((ActuatorSupport.shapeEntry a.actuators w F).actuatorParams i)
    ((ActuatorSupport.shapeEntry a.actuators w F).actuators i)
  flip : ∀ i, FlipKeys ((ActuatorSupport.shapeEntry a.actuators w F).actuatorParams i)
    ((ActuatorSupport.shapeEntry a.actuators w F).actuators i)

theorem PackedLayout.actuatorModes (a : PackedLayout l) (w : Tensor P)
    (D : CellLayerData k C nE nM) (F : GivenShapeEntry k) (mode : a.ModalFacts w F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w D F).cert.actuator i) :
    ActuatorModes D (ActuatorSupport.shapeEntry a.actuators w F) :=
  ⟨field, mode.modes, mode.regular⟩

def PackedLayout.sampler (a : PackedLayout l) (D : CellLayerData k C nE nM)
    (F : GivenShapeEntry k) (w : (a.certificate D.azimuthOrder).witness)
    (mode : a.ModalFacts w.val F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w.val D F).cert.actuator i) :
    Sampler D :=
  (samplerOfActuatorSupport a.actuators (a.actuatorWitness D.azimuthOrder w) D F
    (fun i => (mode.modes i).velocity) mode.conjugate mode.flip).ofPhysicalEq rfl field

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
