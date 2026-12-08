import Translation.RealRowGram
import Translation.PinFourierGeometry
import Translation.FourierReference

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open FourierReference PinFourier
open Classical
noncomputable section

variable {n rows : ℕ}

def activeLabel (R : RowValues n rows) (a : Fin rows) (z : ℝ) : Harmonic :=
  if 0 ≤ z then R.labelOf a else labelFlip (R.labelOf a)

def reflectedTest (R : RowValues n rows) (box : Fin n → CellBox)
    (a : Fin rows) (c : Fin 3) (r z : ℝ) : ℂ :=
  (if 0 ≤ z then 1 else (frameSign c : ℂ)) *
    (scaledTest R a c).eval (box (R.cellOf a)) (r, |z|)

private theorem flip_involution (ι : Harmonic) : labelFlip (labelFlip ι) = ι := by
  rcases ι with ⟨n, t⟩
  apply Prod.ext <;> simp [labelFlip]

private theorem flip_iff (ι κ : Harmonic) : labelFlip ι = κ ↔ ι = labelFlip κ := by
  constructor <;> intro h
  · rw [← h, flip_involution]
  · rw [h, flip_involution]

private theorem eval_zero (K : CellBox) (p : ℝ × ℝ) : CellPoly.zero.eval K p = 0 := by
  simp [CellPoly.zero, CellPoly.eval]

private theorem planeValue_scaled (R : RowValues n rows) (box : Fin n → CellBox)
    (a : Fin rows) (c : Fin 3) (r z : ℝ) (ι : Harmonic) :
    (R.generator a).planeValue box (R.cellOf a) ι c (r,z) =
      if ι = activeLabel R a z then reflectedTest R box a c r z else 0 := by
  classical
  by_cases hz : 0 ≤ z
  · by_cases hι : ι = R.labelOf a
    · simp [CellVecField.planeValue, labelValueAt, activeLabel, reflectedTest, hz, hι,
        RowValues.generator, scaledTest, abs_of_nonneg hz]
    · simp [CellVecField.planeValue, labelValueAt, activeLabel, reflectedTest, hz, hι,
        RowValues.generator, eval_zero]
  · by_cases hι : ι = labelFlip (R.labelOf a)
    · simp [CellVecField.planeValue, labelValueAt, activeLabel, reflectedTest, hz, hι,
        RowValues.generator, scaledTest, abs_of_neg (lt_of_not_ge hz), flip_involution]
    · have no : labelFlip ι ≠ R.labelOf a := fun h => hι ((flip_iff _ _).mp h)
      simp [CellVecField.planeValue, labelValueAt, activeLabel, reflectedTest, hz, hι, no,
        RowValues.generator, eval_zero]

/-- At every positive radius the generator has one complex amplitude before
taking a real part, with the reflected harmonic selected below the mid-plane. -/
theorem generatorField_cyl (R : RowValues n rows) (box : Fin n → CellBox)
    (m : ℕ) (a : Fin rows) (σ r θ z : ℝ) (hr : 0 < r) :
    R.generatorField box m a σ (cylPoint r θ z) =
      if (r, |z|) ∈ (box (R.cellOf a)).rect then
        ∑ c : Fin 3, (labelPhase m (activeLabel R a z) σ θ * reflectedTest R box a c r z).re
          • Breakdown.CertCell.frameUnit θ c
      else 0 := by
  classical
  unfold RowValues.generatorField CellVecField.field
  rw [Finset.sum_eq_single (R.cellOf a)]
  · have mem := mem_solid_cyl (box (R.cellOf a)) (r,z) θ hr.le
    by_cases h : (r, |z|) ∈ (box (R.cellOf a)).rect
    · rw [ite_eq_left h, Set.indicator_of_mem (mem.mpr h)]
      simp_rw [pointPlane_cyl (r,z) θ hr.le, angle_frame r θ z hr,
        phase_angle m _ σ r θ z hr, planeValue_scaled]
      rw [Finset.sum_eq_single (activeLabel R a z)]
      · simp
      · intro ι _ hι
        simp [hι]
      · intro h
        exact (h (by
          simp only [RowValues.generator, ite_true]
          unfold activeLabel
          split_ifs <;> simp)).elim
    · rw [ite_eq_right h, Set.indicator_of_notMem (fun hmem => h (mem.mp hmem))]
  · intro K _ hK
    by_cases mem : cylPoint r θ z ∈ (box K).solid
    · rw [Set.indicator_of_mem mem]
      simp [RowValues.generator, hK]
    · exact Set.indicator_of_notMem mem _
  · simp

end
end AlpogeBuckmaster.Translation.RealRowGram
