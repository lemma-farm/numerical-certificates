import Translation.RowGram

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CellCert.CellAnalysis
open MeasureTheory CellPolynomials
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

/-- Only the listed harmonics of the shared actuator values contribute to the model. -/
def actuatorModelPoly (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (l : Fin k) (c : Fin 3) : CellPoly :=
  if ι ∈ (D.actuatorValues l).labels K then (D.actuatorValues l).comp K ι c else CellPoly.zero

/-- The actuator column uses the same (r\,dr\,dz) moments as the test Gram. -/
def finiteActuatorRow (D : CellLayerData k C nE nM) (K : Fin D.mesh.count) (ι : ℤ × ℤ)
    (φ : Fin 3 → CellPoly) (l : Fin k) : ℂ :=
  ∑ c : Fin 3, polynomialPairing (D.mesh.box K) (actuatorModelPoly D K ι l c) (φ c)

/-- Link the finite actuator coefficients to the actual model field used in the assembly.
The plane identity suffices almost everywhere on each cell and is needed only for the
actuator indices that enter the row matrix. -/
def ActuatorQuadratureMatches (A : AssemblyEntry D R) : Prop :=
  ∀ K (l : Fin k) ι c,
    (fun p => labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel (l : ℕ)) p c)
      =ᵐ[volume.restrict (D.mesh.box K).rect] (actuatorModelPoly D K ι l c).eval (D.mesh.box K)

theorem actuatorRow_eq_finite (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (mesh : IsCellMesh D.mesh) (ι : ℤ × ℤ) (φ : Fin 3 → CellPoly) (l : Fin k)
    (b : ℝ → Space → Space)
    (h : ∀ c, (fun p => labelVel D.azimuthOrder ι b p c) =ᵐ[volume.restrict (D.mesh.box K).rect]
      (actuatorModelPoly D K ι l c).eval (D.mesh.box K)) :
    actuatorRow D K ι φ b = finiteActuatorRow D K ι φ l := by
  let box := D.mesh.box K
  let f (c : Fin 3) (p : ℝ × ℝ) := (p.1 : ℂ) *
    ((actuatorModelPoly D K ι l c).eval box p * starRingEnd ℂ ((φ c).eval box p))
  have hcont (c : Fin 3) : Continuous (f c) := by
    simp only [f, CellPoly.eval, CellBox.refR, CellBox.refZ]
    fun_prop
  calc
    _ = ∫ p in box.rect, ∑ c : Fin 3, f c p := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr h] with p hp
      simp [f, box, Finset.mul_sum, hp]
    _ = ∑ c : Fin 3, ∫ p in box.rect, f c p :=
      integral_finsetSum _ fun c _ =>
        (hcont c).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    _ = _ := by
      simp only [finiteActuatorRow, polynomialPairing_eq box (mesh.box_valid K), f, box]

/-- The finite actuator column of the paper's row entry in the shared assembly. -/
theorem actuatorRow_entry_eq {A : AssemblyEntry D R} (h : ActuatorQuadratureMatches A)
    (mesh : IsCellMesh D.mesh) (K : Fin D.mesh.count) (i : Fin (A.blocks K).rowCount) (l : Fin k) :
    actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i)
        ((A.blocks K).actuatorModel (l : ℕ)) =
      finiteActuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) l :=
  actuatorRow_eq_finite D K mesh _ _ l _ (h K l _)

theorem actuatorModelPoly_regular (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (l : Fin k) (c : Fin 3) (b : ℝ → Space → Space)
    (h : (fun p => labelVel D.azimuthOrder ι b p c) =ᵐ[volume.restrict (D.mesh.box K).rect]
      (actuatorModelPoly D K ι l c).eval (D.mesh.box K)) :
    AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ι b p c)
      (volume.restrict (D.mesh.box K).rect) ∧
    IntegrableOn (fun p => p.1 * ‖labelVel D.azimuthOrder ι b p c‖ ^ 2) (D.mesh.box K).rect := by
  let box := D.mesh.box K
  let P := actuatorModelPoly D K ι l c
  have cont : Continuous (P.eval box) := by
    unfold CellPoly.eval CellBox.refR CellBox.refZ
    fun_prop
  have weight : Continuous (fun p : ℝ × ℝ => p.1 * ‖P.eval box p‖ ^ 2) :=
    continuous_fst.mul (cont.norm.pow 2)
  refine ⟨cont.aestronglyMeasurable.congr h.symm, ?_⟩
  exact (weight.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).congr
    (h.symm.mono fun p hp => by
      change p.1 * ‖(actuatorModelPoly D K ι l c).eval (D.mesh.box K) p‖ ^ 2 =
        p.1 * ‖labelVel D.azimuthOrder ι b p c‖ ^ 2
      rw [hp])

end
end AlpogeBuckmaster.Translation.AssemblyRows
