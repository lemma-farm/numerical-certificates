import Translation.AssemblyRowActuatorQuadrature
import Translation.FourierReference

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CertCell.GivenShape
open MeasureTheory
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- If the selected actuator model is itself decoded from a shape, its known
Fourier formula reduces the polynomial link to a comparison of finite key sums
with the cell's actuator coefficients. -/
theorem actuatorQuadratureMatches_of_shape {A : AssemblyEntry D R}
    (params : Fin D.mesh.count → Fin k → ShapeParams)
    (keys : Fin D.mesh.count → Fin k → TimeFieldData)
    (model : ∀ K (l : Fin k), (A.blocks K).actuatorModel (l : ℕ) =
      shapeInfoField (params K l) (keys K l))
    (modes : ∀ K (l : Fin k), FourierReference.VelocityFormula (params K l) (keys K l))
    (samples : ∀ K (l : Fin k) ι (c : Fin 3),
      (fun p =>
        ∑ κ ∈ FourierReference.matchingKeys (params K l).azimuthOrder (keys K l)
          (labelHarmonic D.azimuthOrder ι),
          keyVector (params K l) κ ((keys K l).amp κ) 0 (planePoint p) c)
        =ᵐ[volume.restrict (D.mesh.box K).rect] (actuatorModelPoly D K ι l c).eval (D.mesh.box K)) :
    ActuatorQuadratureMatches A := by
  intro K l ι c
  filter_upwards [samples K l ι c] with p hp
  rw [model K l, labelVel, modes K l, Finset.sum_apply]
  exact hp

end
end AlpogeBuckmaster.Translation.AssemblyRows
