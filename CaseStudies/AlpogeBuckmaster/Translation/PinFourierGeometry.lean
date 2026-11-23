import PaperDefinitions
import Translation.InstanceDataModelEvalFrame

namespace AlpogeBuckmaster.Translation.PinFourier
open Breakdown Breakdown.CertCell Breakdown.CoerciveWeak
open Breakdown.CellCert.CellAnalysis (CellBox cylPoint cylHeight radialUnit angularUnit axialUnit)
open private frameMap_coord from Translation.FarFieldVort
open Classical
open private sum_coord from Translation.DefectFieldsCoordinates
noncomputable section

theorem rotation_zero (φ : ℝ) (y : Space) :
    axialRot φ y 0 = Real.cos φ * y 0 - Real.sin φ * y 1 := by simp [axialRot, unitVector]

theorem rotation_one (φ : ℝ) (y : Space) :
    axialRot φ y 1 = Real.sin φ * y 0 + Real.cos φ * y 1 := by simp [axialRot, unitVector]

theorem rotation_two (φ : ℝ) (y : Space) :
    axialRot φ y 2 = y 2 := by simp [axialRot, unitVector]

theorem cylindrical_zero (r φ z : ℝ) : cylPoint r φ z 0 = r * Real.cos φ := by simp [cylPoint]
theorem cylindrical_one (r φ z : ℝ) : cylPoint r φ z 1 = r * Real.sin φ := by simp [cylPoint]
theorem cylindrical_two (r φ z : ℝ) : cylPoint r φ z 2 = z := by simp [cylPoint]

theorem axialRot_planePoint (p : ℝ × ℝ) (φ : ℝ) :
    axialRot φ (planePoint p) = cylPoint p.1 φ p.2 := by
  ext a
  fin_cases a <;> simp [rotation_zero, rotation_one, rotation_two, planePoint,
    cylindrical_zero, cylindrical_one, cylindrical_two, mul_comm]

theorem pointPlane_cyl (p : ℝ × ℝ) (φ : ℝ) (hr : 0 ≤ p.1) :
    pointPlane (cylPoint p.1 φ p.2) = p := by
  have norm : (p.1 * Real.cos φ)^2 + (p.1 * Real.sin φ)^2 = p.1 ^ 2 := by
    calc
      _ = p.1 ^ 2 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  apply Prod.ext
  · simp [pointPlane, cylindrical_zero, cylindrical_one, norm, hr]
  · simp [pointPlane, cylindrical_two]

/-- The indicator of a closed solid is constant on each fixed cylindrical orbit. -/
theorem mem_solid_cyl (box : CellBox) (p : ℝ × ℝ) (φ : ℝ) (hr : 0 ≤ p.1) :
    cylPoint p.1 φ p.2 ∈ box.solid ↔ (p.1, |p.2|) ∈ box.rect := by
  have rad : Breakdown.CellCert.CellAnalysis.cylRadius (cylPoint p.1 φ p.2) = p.1 :=
    congrArg Prod.fst (pointPlane_cyl p φ hr)
  simp [CellBox.solid, CellBox.rect, rad, cylHeight, cylindrical_two, and_assoc]
  tauto

theorem frame_coord (θ : ℝ) (a i : Fin 3) :
    frameUnit θ a i = (!![Real.cos θ, -Real.sin θ, 0;
      Real.sin θ, Real.cos θ, 0; 0, 0, 1] : Matrix (Fin 3) (Fin 3) ℝ) i a := by
  fin_cases a <;> fin_cases i <;> norm_num [frameUnit, radialUnit, angularUnit, axialUnit]

private def rotationCLM (θ : ℝ) : Space →L[ℝ] Space :=
  ∑ i : Fin 3, (innerSL ℝ (unitVector i)).smulRight (frameUnit θ i)

private theorem standard_inner (y : Space) (i : Fin 3) : inner ℝ (unitVector i) y = y i := by
  simp [unitVector, EuclideanSpace.inner_single_left]

private theorem rotationCLM_apply (θ : ℝ) (y : Space) : rotationCLM θ y = axialRot θ y := by
  ext a
  simp only [rotationCLM, sum_apply, sum_coord,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, standard_inner, PiLp.smul_apply, smul_eq_mul]
  fin_cases a <;> simp [rotation_zero, rotation_one, rotation_two, Fin.sum_univ_three, frame_coord] <;> ring

theorem rotation_sum {α : Type} (s : Finset α) (f : α → Space) (θ : ℝ) :
    axialRot θ (∑ i ∈ s, f i) = ∑ i ∈ s, axialRot θ (f i) := by
  simp only [← rotationCLM_apply, map_sum]

theorem rotation_unit (φ : ℝ) (a : Fin 3) :
    axialRot φ (unitVector a) = frameUnit φ a := by
  ext i
  fin_cases a <;> fin_cases i <;>
    simp [rotation_zero, rotation_one, rotation_two, unitVector, frame_coord]

private theorem rotation_frame (θ φ : ℝ) (a : Fin 3) :
    axialRot (-φ) (frameUnit θ a) = frameUnit (θ - φ) a := by
  ext i
  fin_cases a <;> fin_cases i <;>
    simp [rotation_zero, rotation_one, rotation_two, frame_coord, Real.cos_sub, Real.sin_sub] <;> ring

private theorem frame_dot (θ φ : ℝ) (a b : Fin 3) :
    (∑ i : Fin 3, frameUnit θ a i * frameUnit φ b i) = frameUnit (θ - φ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, frame_coord, Real.cos_sub, Real.sin_sub] <;> ring

theorem frame_corotate (θ φ : ℝ) (M : Fin 3 → Fin 3 → ℝ) (a b : Fin 3) :
    axialRot (-φ) (CellMatField.frameMap θ M (axialRot φ (unitVector b))) a =
      ∑ i : Fin 3, ∑ j : Fin 3, M i j * frameUnit (θ - φ) i a * frameUnit (θ - φ) j b := by
  have apply (y : Space) :
      CellMatField.frameMap θ M y = ∑ i : Fin 3,
        (∑ j : Fin 3, M i j * ∑ d : Fin 3, frameUnit θ j d * y d) • frameUnit θ i := by
    ext c
    simp only [frameMap_coord, sum_coord, PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [rotation_unit, apply, ← rotationCLM_apply]
  simp only [map_sum, map_smul, rotationCLM_apply, rotation_frame,
    sum_coord, PiLp.smul_apply, smul_eq_mul, frame_dot, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem angle_zero_radius (φ z : ℝ) : pointAngle (cylPoint 0 φ z) = 0 := by
  simp [pointAngle, cylindrical_zero, cylindrical_one, Complex.arg_zero]

theorem angle_cis (r φ z : ℝ) (hr : 0 < r) :
    Complex.exp ((pointAngle (cylPoint r φ z) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := by
  let q := (cylPoint r φ z 0 : ℂ) + (cylPoint r φ z 1 : ℂ) * Complex.I
  have qp : q = (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    simp [q, cylindrical_zero, cylindrical_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, mul_assoc]
  have nr : ‖q‖ = r := by
    rw [qp, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    simp [Complex.norm_exp]
  have eq := Complex.norm_mul_exp_arg_mul_I q
  change (‖q‖ : ℂ) * Complex.exp ((q.arg : ℂ) * Complex.I) = q at eq
  change Complex.exp ((q.arg : ℂ) * Complex.I) = _
  rw [nr] at eq
  have nz : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  exact mul_left_cancel₀ nz (eq.trans qp)

theorem angle_frame (r φ z : ℝ) (hr : 0 < r) :
    frameUnit (pointAngle (cylPoint r φ z)) = frameUnit φ := by
  have e := angle_cis r φ z hr
  have cos : Real.cos (pointAngle (cylPoint r φ z)) = Real.cos φ := by
    simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using congrArg Complex.re e
  have sin : Real.sin (pointAngle (cylPoint r φ z)) = Real.sin φ := by
    simpa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using congrArg Complex.im e
  funext i
  ext a
  fin_cases i <;> fin_cases a <;> simp [frame_coord, cos, sin]

theorem phase_angle (m : ℕ) (ι : ℤ × ℤ) (σ r φ z : ℝ) (hr : 0 < r) :
    labelPhase m ι σ (pointAngle (cylPoint r φ z)) = labelPhase m ι σ φ := by
  unfold labelPhase
  simp only [Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul]
  rw [angle_cis r φ z hr]

theorem angle_frame_sub (r φ z : ℝ) (hr : 0 < r) :
    frameUnit (pointAngle (cylPoint r φ z) - φ) = frameUnit 0 := by
  funext i
  rw [← rotation_frame, angle_frame r φ z hr, rotation_frame, sub_self]

end
end AlpogeBuckmaster.Translation.PinFourier
