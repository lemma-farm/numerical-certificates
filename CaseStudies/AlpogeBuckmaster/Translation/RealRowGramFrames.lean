import Translation.RealRowGramGenerators

namespace AlpogeBuckmaster.Translation.RealRowGram
open Breakdown Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open FourierReference PinFourier
open Classical
noncomputable section

variable {n rows : ℕ}

private theorem frameUnit_inner (θ : ℝ) (a b : Fin 3) :
    inner ℝ (Breakdown.CertCell.frameUnit θ a) (Breakdown.CertCell.frameUnit θ b) =
      if a = b then 1 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;>
    simp [frame_coord, real_inner_comm, RCLike.inner_apply, mul_comm, mul_neg, neg_mul,
      ← pow_two, Real.sin_sq_add_cos_sq, Real.cos_sq_add_sin_sq]

private theorem frame_sum_inner (θ : ℝ) (x y : Fin 3 → ℝ) :
    inner ℝ (∑ c : Fin 3, x c • Breakdown.CertCell.frameUnit θ c)
      (∑ c : Fin 3, y c • Breakdown.CertCell.frameUnit θ c) = ∑ c : Fin 3, x c * y c := by
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, frameUnit_inner,
    mul_ite, mul_one, mul_zero]
  simp [Finset.sum_ite_eq']

def generatorComponent (R : RowValues n rows) (box : Fin n → CellBox) (m : ℕ)
    (a : Fin rows) (c : Fin 3) (σ r θ z : ℝ) : ℝ :=
  (labelPhase m (activeLabel R a z) σ θ * reflectedTest R box a c r z).re

theorem generatorField_inner_cyl (R : RowValues n rows) (box : Fin n → CellBox)
    (m : ℕ) (a b : Fin rows) (σ r θ z : ℝ) (hr : 0 < r) (same : R.cellOf a = R.cellOf b) :
    inner ℝ (R.generatorField box m a σ (cylPoint r θ z))
      (R.generatorField box m b σ (cylPoint r θ z)) =
        if (r, |z|) ∈ (box (R.cellOf a)).rect then
          ∑ c : Fin 3, generatorComponent R box m a c σ r θ z * generatorComponent R box m b c σ r θ z
        else 0 := by
  rw [generatorField_cyl R box m a σ r θ z hr, generatorField_cyl R box m b σ r θ z hr,
    ← same]
  split_ifs with mem
  · exact frame_sum_inner ..
  · simp

end
end AlpogeBuckmaster.Translation.RealRowGram
