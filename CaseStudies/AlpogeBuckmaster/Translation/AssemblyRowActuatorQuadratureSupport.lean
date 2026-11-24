import Translation.AssemblyRowActuatorQuadrature
import Translation.AssemblyRowCrossBounded

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown Breakdown.CertCell Breakdown.CertCell.Assembly Breakdown.CellCert.CellAnalysis
open MeasureTheory CellPolynomials
noncomputable section

variable {D : CellLayerData k C nE nM} {R : CellCalculus.CellCalculusEntry D}

theorem finiteActuatorRow_zero_off_support (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (φ : Fin 3 → CellPoly) (l : Fin k) (hι : ι ∉ (D.actuatorValues l).labels K) :
    finiteActuatorRow D K ι φ l = 0 := by
  have poly (c : Fin 3) : actuatorModelPoly D K ι l c = CellPoly.zero :=
    ite_eq_right hι
  simp only [finiteActuatorRow, poly]
  simp [polynomialPairing, CellPoly.zero]

/-- The finite indices are regular by their coefficient model. A zero
extension supplies regularity for the unused natural-number indices. -/
theorem actuator_model_regular_of_matches {A : AssemblyEntry D R}
    (matchModel : ActuatorQuadratureMatches A)
    (outside : ∀ K l, k ≤ l → (A.blocks K).actuatorModel l = 0) :
    ∀ K l ι c,
      AEStronglyMeasurable (fun p => labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c)
        (volume.restrict (D.mesh.box K).rect) ∧
      IntegrableOn (fun p => p.1 * ‖labelVel D.azimuthOrder ι ((A.blocks K).actuatorModel l) p c‖ ^ 2)
        (D.mesh.box K).rect := by
  intro K l ι c
  by_cases h : l < k
  · exact actuatorModelPoly_regular D K ι ⟨l, h⟩ c _ (matchModel K ⟨l, h⟩ ι c)
  · rw [outside K l (Nat.le_of_not_gt h)]
    simp [labelVel, modeVel, modeAverage, axialRot]
    exact aestronglyMeasurable_const

private theorem planePoint_radius (p : ℝ × ℝ) : (pointPlane (planePoint p)).1 = |p.1| := by
  norm_num [pointPlane, planePoint, cylPoint, PiLp.single_apply, PiLp.add_apply, Real.sqrt_sq_eq_abs]

/-- Both signs of the shape's harmonic support matter because the actuator is real. -/
theorem actuatorRow_zero_off_harmonics (D : CellLayerData k C nE nM) (K : Fin D.mesh.count)
    (ι : ℤ × ℤ) (φ : Fin 3 → CellPoly) (b : ℝ → Space → Space) (S : Finset (ℤ × ℤ))
    (shape : Instance.ActuatorShapeFacts D.azimuthOrder S b)
    (excluded : ∀ α ∈ S, labelHarmonic D.azimuthOrder ι ≠ labelHarmonic D.azimuthOrder α ∧
      labelHarmonic D.azimuthOrder ι ≠ -labelHarmonic D.azimuthOrder α) :
    actuatorRow D K ι φ b = 0 := by
  unfold actuatorRow
  trans ∫ _ in (D.mesh.box K).rect, (0 : ℂ)
  · apply integral_congr_ae
    filter_upwards [ae_radial_ne_zero (D.mesh.box K)] with p hp
    have radial : (pointPlane (planePoint p)).1 ≠ 0 := by
      rw [planePoint_radius]
      exact abs_ne_zero.mpr hp
    have zero : modeVel (labelHarmonic D.azimuthOrder ι) b 0 (planePoint p) = 0 := by
      by_contra nz
      obtain ⟨α, hα, eq | eq⟩ := shape.modes_in _ _ _ radial nz
      · exact (excluded α hα).1 eq.symm
      · exact (excluded α hα).2 (by rw [eq, neg_neg])
    simp [labelVel, zero]
  · simp

/-- The paper's off-row agreement follows where both the actual actuator and
its finite model lack that harmonic. -/
theorem actuatorRow_off_rows_of_support {A : AssemblyEntry D R}
    (matchModel : ActuatorQuadratureMatches A) (mesh : IsCellMesh D.mesh)
    (S : Fin k → Finset (ℤ × ℤ))
    (shape : ∀ l, Instance.ActuatorShapeFacts D.azimuthOrder (S l) (D.cert.actuator l))
    (support : ∀ K i, (A.blocks K).rowLabel i ∉ (A.blocks K).actuatorRows → ∀ l : Fin k,
      (A.blocks K).rowLabel i ∉ (D.actuatorValues l).labels K ∧
      ∀ α ∈ S l,
        labelHarmonic D.azimuthOrder ((A.blocks K).rowLabel i) ≠ labelHarmonic D.azimuthOrder α ∧
        labelHarmonic D.azimuthOrder ((A.blocks K).rowLabel i) ≠ -labelHarmonic D.azimuthOrder α) :
    ∀ K i, (A.blocks K).rowLabel i ∉ (A.blocks K).actuatorRows → ∀ l : Fin k,
      actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i) (D.cert.actuator l)
        = actuatorRow D K ((A.blocks K).rowLabel i) (rowTestPoly D K (A.blocks K) i)
            ((A.blocks K).actuatorModel (l : ℕ)) := by
  intro K i hi l
  rw [actuatorRow_entry_eq matchModel mesh K i l,
    finiteActuatorRow_zero_off_support D K _ _ l (support K i hi l).1]
  exact actuatorRow_zero_off_harmonics D K _ _ _ (S l) (shape l) (support K i hi l).2

end
end AlpogeBuckmaster.Translation.AssemblyRows
