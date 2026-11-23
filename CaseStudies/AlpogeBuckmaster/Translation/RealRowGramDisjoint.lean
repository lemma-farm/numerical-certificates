import Translation.RealRowGram
import Translation.PressureTensorAE

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis MeasureTheory
open private ae_coord_sq_ne from Translation.PressureTensorAE
noncomputable section

private theorem not_mem_both_solids_ae (K L : CellBox) (apart : volume (K.rect ∩ L.rect) = 0) :
    ∀ᵐ y : Space ∂volume, ¬ (y ∈ K.solid ∧ y ∈ L.solid) := by
  let r := max K.r₁ L.r₁
  let z := max K.z₁ L.z₁
  let r' := min K.r₂ L.r₂
  let z' := min K.z₂ L.z₂
  have intervals : K.rect ∩ L.rect = Set.Icc r r' ×ˢ Set.Icc z z' := by
    ext p
    simp only [CellBox.rect, Set.mem_inter_iff, Set.mem_prod, Set.mem_Icc, max_le_iff, le_min_iff, r, z, r', z']
    tauto
  rw [intervals, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc] at apart
  have thin : r' ≤ r ∨ z' ≤ z := by
    by_contra! h
    exact (mul_ne_zero (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h.1)))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr h.2)))) apart
  rcases thin with radial | height
  · have meas : Measurable (fun x : Fin 2 → ℝ => r ^ 2 - (x 0) ^ 2) :=
      measurable_const.sub ((measurable_pi_apply (0 : Fin 2)).pow_const 2)
    filter_upwards [ae_coord_sq_ne 0 _ meas] with y hy
    intro mem
    change (y 0) ^ 2 ≠ r ^ 2 - (y 1) ^ 2 at hy
    have eq : Breakdown.CellCert.CellAnalysis.cylRadius y = r :=
      le_antisymm ((le_min mem.1.2.1 mem.2.2.1).trans radial) (max_le mem.1.1 mem.2.1)
    have sq : (Breakdown.CellCert.CellAnalysis.cylRadius y) ^ 2 = (y 0) ^ 2 + (y 1) ^ 2 :=
      Real.sq_sqrt (by positivity)
    rw [eq] at sq
    exact hy (by linarith)
  · filter_upwards [ae_coord_sq_ne 2 (fun _ => z ^ 2) measurable_const] with y hy
    intro mem
    have eq : |cylHeight y| = z :=
      le_antisymm ((le_min mem.1.2.2.2 mem.2.2.2.2).trans height) (max_le mem.1.2.2.1 mem.2.2.2.1)
    change (cylHeight y) ^ 2 ≠ z ^ 2 at hy
    exact hy ((sq_abs _).symm.trans (congrArg (fun t : ℝ => t ^ 2) eq))

variable {n rows : ℕ}

theorem generatorField_zero_off_cell (R : RowValues n rows) (box : Fin n → CellBox) (m : ℕ)
    (a : Fin rows) (σ : ℝ) (y : Space) (hy : y ∉ (box (R.cellOf a)).solid) :
    R.generatorField box m a σ y = 0 := by
  classical
  unfold RowValues.generatorField CellVecField.field
  apply Finset.sum_eq_zero
  intro K _
  by_cases hk : K = R.cellOf a
  · subst K
    exact Set.indicator_of_notMem hy _
  · by_cases mem : y ∈ (box K).solid
    · rw [Set.indicator_of_mem mem]
      simp [RowValues.generator, hk]
    · exact Set.indicator_of_notMem mem _

/-- Different cells give orthogonal generators, including cells that touch
along a cylindrical face or the reflection plane. -/
theorem fieldPairingMatrix_off_cell {M : CellMesh} (valid : IsCellMesh M) (R : RowValues M.count rows)
    (m : ℕ) (a b : Fin rows) (hab : R.cellOf a ≠ R.cellOf b) :
    R.fieldPairingMatrix M.box m a b = 0 := by
  have eq (σ : ℝ) :
      (∫ y, inner ℝ (R.generatorField M.box m a σ y) (R.generatorField M.box m b σ y)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [not_mem_both_solids_ae _ _ (valid.boxes_apart _ _ hab)] with y hy
    by_cases ha : y ∈ (M.box (R.cellOf a)).solid
    · rw [generatorField_zero_off_cell R M.box m b σ y (fun hb => hy ⟨ha, hb⟩)]
      simp
    · rw [generatorField_zero_off_cell R M.box m a σ y ha]
      simp
  simp [RowValues.fieldPairingMatrix, periodPairing, eq]

end
end AlpogeBuckmaster.Translation.RealRowGram
