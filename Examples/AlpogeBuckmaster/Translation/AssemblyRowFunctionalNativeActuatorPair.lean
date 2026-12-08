import Translation.AssemblyRowFunctionalNativeActuatorSample
import Translation.PairSurrogatePackedActuator

namespace AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram

open NumericalCertificates RealNode ComplexNode CellCalculusRecord
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
noncomputable section

/-- The row sample and the paired enclosure use the identical compact modal
evaluation of the same candidate. -/
theorem actualSample_of_packed_pair_at {s : RowShift.Layout n} {l : FiniteLayout P s k}
    (a : PairSurrogate.Native.PackedLayout l) (D : CellLayerData k C e m) (F : GivenShapeEntry k)
    (w : (a.certificate D.azimuthOrder).witness) (mode : a.ModalFacts w.val F)
    (field : ∀ i, D.cert.actuator i = (ActuatorSupport.withActuators a.actuators w.val D F).cert.actuator i)
    (walls : TensorMap [P] [Vec 4]) (i : Fin k) (label : ℤ × ℤ) (u v σ θ ε : ℝ) (j : Fin 3) :
    let p := CellLeafQuery.point (CellLeafQuery.decodeBox walls w.val) u v
    let sample := a.sampler D F w mode field
    vectorAt (actualSample a.actuators walls D.azimuthOrder i label) (.cons w.val (inputs u v σ θ ε)) j =
      ((sample.velocity i label).eval (FourierReference.velocityInputs (sample.data i) 0 (planePoint p))).get .here
        (vecCoord j) :=
  actualSample_of_support_at a.actuators (a.actuatorWitness D.azimuthOrder w) D D F
    (fun i => (mode.modes i).velocity) mode.conjugate mode.flip rfl field walls i label u v σ θ ε j

end
end AlpogeBuckmaster.Translation.AssemblyRows.NativeProgram
