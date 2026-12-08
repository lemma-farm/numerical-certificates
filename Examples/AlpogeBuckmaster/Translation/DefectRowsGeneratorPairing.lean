import Translation.DefectRowsAE

namespace AlpogeBuckmaster.Translation.DefectRows
open Breakdown Breakdown.CertCell Breakdown.CellReduction.Instantiation
open MeasureTheory Matrix
noncomputable section

variable {D : CellLayerData k C nE nM}

/-- A raw row generator uses the same compact cells as the normalized rows. -/
theorem generator_zero_outside (D : CellLayerData k C nE nM) (a : Fin D.cert.rowCount)
    (σ : ℝ) (y : Space) (hy : meshRadius D.mesh < ‖y‖) :
    D.rows.generatorField D.mesh.box D.azimuthOrder a σ y = 0 := by
  unfold RowValues.generatorField CellVecField.field
  apply Finset.sum_eq_zero
  intro K _
  exact Set.indicator_of_notMem (fun hm => hy.not_ge (norm_le_meshRadius hm)) _

abbrev GeneratorChecks (F : ℝ → Space → Space) (cap : Fin D.cert.rowCount → ℝ) (degree : ℕ) :=
  ∀ a, OffsetEnclosure.PairingChecks degree (meshRadius D.mesh) 0 (cap a)
    F (D.rows.generatorField D.mesh.box D.azimuthOrder a)

def generatorPairings (D : CellLayerData k C nE nM) (F : ℝ → Space → Space) :
    Fin D.cert.rowCount → ℝ :=
  fun a => periodPairing F (D.rows.generatorField D.mesh.box D.azimuthOrder a)

theorem generatorPairings_le {F : ℝ → Space → Space} {cap : Fin D.cert.rowCount → ℝ}
    (checks : GeneratorChecks F cap degree) (a : Fin D.cert.rowCount) :
    |generatorPairings D F a| ≤ cap a := by
  unfold generatorPairings
  rw [OffsetEnclosure.periodPairing_eq_ballPairing_of_right (generator_zero_outside D a)]
  simpa only [sub_zero] using (checks a).bound_pairing (meshRadius_nonneg D.mesh)

theorem normalized_pairings_eq {τ : ℝ} (rows : Instance.IsRowInstance D τ)
    {F : ℝ → Space → Space} {cap : Fin D.cert.rowCount → ℝ} (checks : GeneratorChecks F cap degree)
    (a : Fin D.cert.rowCount) :
    periodPairing F (D.cert.rowField a) =
      (D.rows.mix D.mesh.box D.azimuthOrder *ᵥ generatorPairings D F) a := by
  let gen := D.rows.generatorField D.mesh.box D.azimuthOrder
  let m := D.rows.mix D.mesh.box D.azimuthOrder
  let ball := Metric.closedBall (0 : Space) (meshRadius D.mesh)
  let I (i : Fin D.cert.rowCount) (t : ℝ) : ℝ := ∫ y in ball, inner ℝ (F t y) (gen i t y)
  have htime (i : Fin D.cert.rowCount) : IntegrableOn (I i) (Set.Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (checks i).timeIntegrable
  have spatial (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
      (∫ y in ball, inner ℝ (F t y) (D.cert.rowField a t y)) = ∑ i, m a i * I i t := by
    have point (y : Space) : inner ℝ (F t y) (D.cert.rowField a t y) =
        ∑ i, m a i * inner ℝ (F t y) (gen i t y) := by
      rw [rows.rowField_eq, RowValues.rowFieldOf, inner_sum]
      exact Finset.sum_congr rfl (fun i _ => real_inner_smul_right _ _ _)
    simp_rw [point]
    rw [integral_finsetSum _ (fun i _ => ((checks i).spatialIntegrable t ht).const_mul (m a i))]
    simp_rw [I, integral_const_mul]
    rfl
  rw [OffsetEnclosure.periodPairing_eq_ballPairing_of_right (rowField_zero_outside rows a)]
  unfold generatorPairings mulVec dotProduct
  simp_rw [OffsetEnclosure.periodPairing_eq_ballPairing_of_right (generator_zero_outside D _)]
  unfold ballPairing
  simp_rw [integral_Icc_eq_integral_Ioo]
  rw [setIntegral_congr_fun measurableSet_Ioo spatial]
  rw [integral_finsetSum _ (fun i _ => (htime i).const_mul (m a i))]
  simp_rw [integral_const_mul]
  rfl

end
end AlpogeBuckmaster.Translation.DefectRows
