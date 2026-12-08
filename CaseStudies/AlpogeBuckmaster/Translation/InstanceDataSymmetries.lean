import PaperDefinitions

namespace AlpogeBuckmaster.Translation.InstanceData
open Breakdown Breakdown.CertCell
noncomputable section

private theorem axialRot_coords (φ : ℝ) (y : Space) :
    axialRot φ y 0 = Real.cos φ*y 0-Real.sin φ*y 1 ∧
    axialRot φ y 1 = Real.sin φ*y 0+Real.cos φ*y 1 ∧ axialRot φ y 2 = y 2 := by
  norm_num [axialRot, unitVector, PiLp.single_apply, PiLp.add_apply, PiLp.smul_apply]

private theorem flipPoint_coords (y : Space) :
    flipPoint y 0 = y 0 ∧ flipPoint y 1 = -y 1 ∧ flipPoint y 2 = -y 2 := by
  norm_num [flipPoint, unitVector, PiLp.single_apply, PiLp.sub_apply, PiLp.smul_apply]

private def axisRotation (φ : ℝ) : Space →ₗᵢ[ℝ] Space where
  toFun := axialRot φ
  map_add' y z := by
    ext i
    fin_cases i <;>
      norm_num [axialRot, unitVector, PiLp.single_apply, PiLp.add_apply, PiLp.smul_apply] <;> ring
  map_smul' a y := by
    ext i
    fin_cases i <;>
      norm_num [axialRot, unitVector, PiLp.single_apply, PiLp.add_apply, PiLp.smul_apply] <;> ring
  norm_map' y := by
    change ‖axialRot φ y‖ = ‖y‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    obtain ⟨y0,y1,y2⟩ := axialRot_coords φ y
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, y0,y1,y2]
    congr 1
    linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.sin_sq_add_cos_sq φ

private def axisRotationEquiv (φ : ℝ) : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective (axisRotation φ) (by
    intro y
    refine ⟨axialRot (-φ) y, ?_⟩
    change axialRot φ (axialRot (-φ) y) = y
    ext i
    obtain ⟨h0,h1,h2⟩ := axialRot_coords φ (axialRot (-φ) y)
    obtain ⟨y0,y1,y2⟩ := axialRot_coords (-φ) y
    fin_cases i
    · change axialRot φ (axialRot (-φ) y) 0 = y 0
      simp only [h0,y0,y1,Real.cos_neg,Real.sin_neg]
      linear_combination y 0 * Real.sin_sq_add_cos_sq φ
    · change axialRot φ (axialRot (-φ) y) 1 = y 1
      simp only [h1,y0,y1,Real.cos_neg,Real.sin_neg]
      linear_combination y 1 * Real.sin_sq_add_cos_sq φ
    · exact h2.trans y2)

private def planeFlip : Space →ₗᵢ[ℝ] Space where
  toFun := flipPoint
  map_add' y z := by
    ext i
    obtain ⟨h0,h1,h2⟩ := flipPoint_coords (y+z)
    obtain ⟨y0,y1,y2⟩ := flipPoint_coords y
    obtain ⟨z0,z1,z2⟩ := flipPoint_coords z
    fin_cases i <;> simp [PiLp.add_apply,h0,h1,h2,y0,y1,y2,z0,z1,z2,add_comm]
  map_smul' a y := by
    ext i
    obtain ⟨h0,h1,h2⟩ := flipPoint_coords (a • y)
    obtain ⟨y0,y1,y2⟩ := flipPoint_coords y
    fin_cases i <;> simp [PiLp.smul_apply,smul_eq_mul,h0,h1,h2,y0,y1,y2]
  norm_map' y := by
    obtain ⟨y0,y1,y2⟩ := flipPoint_coords y
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three, y0,y1,y2]

private def planeFlipEquiv : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.ofSurjective planeFlip (by
    intro y
    refine ⟨flipPoint y, ?_⟩
    change flipPoint (flipPoint y) = y
    ext i
    obtain ⟨h0,h1,h2⟩ := flipPoint_coords (flipPoint y)
    obtain ⟨y0,y1,y2⟩ := flipPoint_coords y
    fin_cases i <;> simp [h0,h1,h2,y0,y1,y2])

private theorem axialRot_zero (y : Space) : axialRot 0 y = y := by
  ext i
  obtain ⟨h0,h1,h2⟩ := axialRot_coords 0 y
  fin_cases i <;> simp [h0,h1,h2]

/-- The two spacetime generators required by the paper's mode class. -/
def modeSymmetries (m : ℕ) : Set Symmetry :=
  {(axisRotationEquiv (Real.pi/m), 1/2), (planeFlipEquiv, 0)}

def withSymmetries (D : CellLayerData k C nE nM) : CellLayerData k C nE nM :=
  {D with cert := {D.cert with symmetries := modeSymmetries D.azimuthOrder}}

theorem isModeClass (m : ℕ) (hm : 0 < m) : Bridge.IsModeClass (modeSymmetries m) m := by
  refine ⟨hm, ⟨(axisRotationEquiv (Real.pi/m),1/2), by simp [modeSymmetries], ?_, rfl⟩,
    ⟨(planeFlipEquiv,0), by simp [modeSymmetries], ?_, rfl⟩⟩
  · intro y
    rfl
  · intro y
    rfl

theorem generatedByClassSymmetries (D : CellLayerData k C nE nM) :
    Instance.GeneratedByClassSymmetries (withSymmetries D) := by
  intro γ hγ
  change γ ∈ modeSymmetries D.azimuthOrder at hγ
  simp only [modeSymmetries, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
  rcases hγ with rfl | rfl
  · refine ⟨1, false, 0, ?_, by norm_num⟩
    intro y
    change axialRot (Real.pi / D.azimuthOrder) y = _
    simp [withSymmetries]
  · refine ⟨0, true, 0, ?_, by norm_num⟩
    intro y
    change flipPoint y = axialRot (0 * (Real.pi / D.azimuthOrder)) (flipPoint y)
    rw [zero_mul, axialRot_zero]

end
end AlpogeBuckmaster.Translation.InstanceData
