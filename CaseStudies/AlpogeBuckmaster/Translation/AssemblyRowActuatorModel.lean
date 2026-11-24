import Translation.AssemblyActuatorModelData
import Translation.AssemblyRowActuatorFourier
import Translation.AssemblyRowActuatorQuadratureSupport
import Translation.PinFourierInterior

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Breakdown.CertCell.Assembly
open MeasureTheory

noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

theorem cellActuatorModel_ae (D : CellLayerData k C nE nM) (mesh : IsCellMesh D.mesh)
    (order : D.azimuthOrder ≠ 0)
    (closed : ∀ l, (D.actuatorValues l).IsConjugateClosed D.mesh.box)
    (K : Fin D.mesh.count) (l : Fin k) (ι : ℤ × ℤ) (c : Fin 3) :
    (fun p => labelVel D.azimuthOrder ι (cellActuatorModel D K l) p c)
      =ᵐ[volume.restrict (D.mesh.box K).rect] (actuatorModelPoly D K ι l c).eval (D.mesh.box K) := by
  have measurable : MeasurableSet (D.mesh.box K).rect := measurableSet_Icc.prod measurableSet_Icc
  filter_upwards [ae_restrict_mem measurable, ae_radial_ne_zero (D.mesh.box K),
    PinFourier.ae_containing_single mesh K] with p hp hr unique
  have valid := mesh.box_valid K
  have radial : 0 < p.1 := lt_of_le_of_ne (valid.r_order.1.trans hp.1.1) hr.symm
  have height : 0 ≤ p.2 := valid.z_order.1.trans hp.2.1
  rw [cellActuatorModel_fin, cellVecField_labelVel_offAxis (D.actuatorValues l)
    D.mesh.box D.azimuthOrder (closed l) order ι p radial height c, unique, Finset.sum_singleton]
  by_cases hi : ι ∈ (D.actuatorValues l).labels K
  · have poly : actuatorModelPoly D K ι l c = (D.actuatorValues l).comp K ι c := ite_eq_left hi
    rw [ite_eq_left hi, poly]
  · have poly : actuatorModelPoly D K ι l c = CellPoly.zero := ite_eq_right hi
    rw [ite_eq_right hi, poly]
    simp [CellPoly.zero, CellPoly.eval]

/-- A row decoded with the canonical model has the paper's polynomial
coefficients almost everywhere, including cells which touch the axis. -/
theorem actuatorQuadratureMatches_of_cellModel {A : AssemblyEntry D R}
    (mesh : IsCellMesh D.mesh) (order : D.azimuthOrder ≠ 0)
    (closed : ∀ l, (D.actuatorValues l).IsConjugateClosed D.mesh.box)
    (model : ∀ K, (A.blocks K).actuatorModel = cellActuatorModel D K) :
    ActuatorQuadratureMatches A := by
  intro K l ι c
  rw [model K]
  exact cellActuatorModel_ae D mesh order closed K l ι c

/-- The residual tests may use the finite model polynomials directly. -/
theorem actuator_loss_eq_polynomial {A : AssemblyEntry D R} (model : ActuatorQuadratureMatches A)
    (K : Fin D.mesh.count) :
    (∑ ι ∈ (A.blocks K).actuatorRows, ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c : Fin 3,
      ‖labelVel D.azimuthOrder ι (D.cert.actuator l) p c -
        labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (l : ℕ)) p c‖ ^ 2)
      =
    ∑ ι ∈ (A.blocks K).actuatorRows, ∫ p in (D.mesh.box K).rect, p.1 * ∑ l, ∑ c : Fin 3,
      ‖labelVel D.azimuthOrder ι (D.cert.actuator l) p c -
        (actuatorModelPoly D K ι l c).eval (D.mesh.box K) p‖ ^ 2 := by
  apply Finset.sum_congr rfl
  intro ι _
  apply integral_congr_ae
  have all : ∀ᵐ p ∂volume.restrict (D.mesh.box K).rect, ∀ (l : Fin k) (c : Fin 3),
      labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (l : ℕ)) p c =
        (actuatorModelPoly D K ι l c).eval (D.mesh.box K) p :=
    ae_all_iff.2 fun l => ae_all_iff.2 fun c => model K l ι c
  filter_upwards [all] with p h
  simp only [h]

end
end AlpogeBuckmaster.Translation.AssemblyRows
