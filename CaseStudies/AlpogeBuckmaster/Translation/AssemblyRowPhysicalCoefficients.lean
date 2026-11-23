import Translation.EnergyLeafMoments

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Polynomial
noncomputable section

private def physicalAxis (lo hi : ℝ) : Polynomial ℂ :=
  C (((hi + lo) / 2 : ℝ) : ℂ) + C (((hi - lo) / 2 : ℝ) : ℂ) * X

private theorem physicalAxis_degree (lo hi : ℝ) : (physicalAxis lo hi).natDegree ≤ 1 := by
  unfold physicalAxis
  apply natDegree_add_le_of_degree_le
  · simp
  · exact (natDegree_C_mul_le _ _).trans natDegree_X_le

private theorem physicalAxis_eval (lo hi x : ℝ) (h : lo < hi) :
    (physicalAxis lo hi).eval (((2*x-lo-hi)/(hi-lo) : ℝ) : ℂ) = x := by
  simp only [physicalAxis, eval_add, eval_C, eval_mul, eval_X, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  congr 1
  field_simp [sub_ne_zero.mpr h.ne']
  ring

private theorem physicalAxisPower_eval (lo hi x : ℝ) (h : lo < hi) (a : Fin (d+1)) :
    (∑ i : Fin (d+1), ((physicalAxis lo hi)^a.val).coeff i.val *
      (((2*x-lo-hi)/(hi-lo) : ℝ) : ℂ)^i.val) = (x : ℂ)^a.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ((physicalAxis lo hi)^a.val).coeff i *
    (((2*x-lo-hi)/(hi-lo) : ℝ) : ℂ)^i), ← Polynomial.eval_eq_sum_range']
  · rw [Polynomial.eval_pow, physicalAxis_eval lo hi x h]
  · exact (show ((physicalAxis lo hi)^a.val).natDegree ≤ a.val by
      simpa only [mul_one] using natDegree_pow_le_of_le a.val (physicalAxis_degree lo hi)).trans_lt a.isLt

/-- Convert a square table of physical monomials to the cell's reference coordinates. -/
def physicalCoefficients (box : CellBox) (c : (Fin (d+1) × Fin (d+1)) → ℂ) : CellPoly :=
  ⟨d, fun i j => ∑ a, c a * ((physicalAxis box.r₁ box.r₂)^a.1.val).coeff i.val *
      ((physicalAxis box.z₁ box.z₂)^a.2.val).coeff j.val⟩

theorem physicalCoefficients_eval (box : CellBox) (valid : IsCellBox box)
    (c : (Fin (d+1) × Fin (d+1)) → ℂ) (p : ℝ × ℝ) :
    (physicalCoefficients box c).eval box p =
      ∑ a, c a * ((p.1 : ℂ)^a.1.val * (p.2 : ℂ)^a.2.val) := by
  let r (a : Fin (d+1)) (i : Fin (d+1)) :=
    ((physicalAxis box.r₁ box.r₂)^a.val).coeff i.val * (box.refR p.1 : ℂ)^i.val
  let z (b : Fin (d+1)) (j : Fin (d+1)) :=
    ((physicalAxis box.z₁ box.z₂)^b.val).coeff j.val * (box.refZ p.2 : ℂ)^j.val
  have rr a : ∑ i, r a i = (p.1 : ℂ)^a.val :=
    physicalAxisPower_eval _ _ _ valid.r_order.2 a
  have zz b : ∑ j, z b j = (p.2 : ℂ)^b.val :=
    physicalAxisPower_eval _ _ _ valid.z_order.2 b
  calc
    _ = ∑ i : Fin (d+1), ∑ j : Fin (d+1), ∑ a, c a * (r a.1 i * z a.2 j) := by
      unfold CellPoly.eval physicalCoefficients
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro a _
      dsimp [r, z]
      ring
    _ = ∑ i : Fin (d+1), ∑ a, ∑ j : Fin (d+1), c a * (r a.1 i * z a.2 j) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ i : Fin (d+1), ∑ j : Fin (d+1), c a * (r a.1 i * z a.2 j) :=
      Finset.sum_comm
    _ = ∑ a, c a * ((∑ i, r a.1 i) * ∑ j, z a.2 j) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
    _ = _ := by simp only [rr, zz]

end
end AlpogeBuckmaster.Translation.AssemblyRows
