import PaperDefinitions

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open MeasureTheory Polynomial Breakdown.CellCert.Reduction
noncomputable section

variable {w : ℝ → ℝ} {a b : ℝ}

private theorem pair_continuous (hw : Continuous w) (P Q : Polynomial ℝ) :
    Continuous (fun x => w x * P.eval x * Q.eval x) :=
  (hw.mul P.continuous).mul Q.continuous

private theorem pair_comm (P Q : Polynomial ℝ) : polyPair w a b P Q = polyPair w a b Q P := by
  unfold polyPair
  congr 1
  funext x
  ring

private theorem pair_sub (hw : Continuous w) (P Q R : Polynomial ℝ) :
    polyPair w a b (P - Q) R = polyPair w a b P R - polyPair w a b Q R := by
  unfold polyPair
  rw [← integral_sub (pair_continuous hw P R).integrableOn_Icc (pair_continuous hw Q R).integrableOn_Icc]
  congr 1
  funext x
  simp only [eval_sub]
  ring

private theorem pair_sum (hw : Continuous w) (is : Finset ι) (f : ι → Polynomial ℝ) (Q : Polynomial ℝ) :
    polyPair w a b (∑ i ∈ is, f i) Q = ∑ i ∈ is, polyPair w a b (f i) Q := by
  unfold polyPair
  rw [← integral_finsetSum is (fun i _ => (pair_continuous hw (f i) Q).integrableOn_Icc)]
  congr 1
  funext x
  simp only [eval_finsetSum, Finset.mul_sum, Finset.sum_mul]

private theorem pair_smul (c : ℝ) (P Q : Polynomial ℝ) :
    polyPair w a b (c • P) Q = c * polyPair w a b P Q := by
  unfold polyPair
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [eval_smul, smul_eq_mul]
  ring

private theorem pair_pos (hw : Continuous w) (hab : a < b) (positive : ∀ x ∈ Set.Ioo a b, 0 < w x)
    (P : Polynomial ℝ) (hP : P ≠ 0) : 0 < polyPair w a b P P := by
  let f := fun x => w x * P.eval x * P.eval x
  have hint : IntegrableOn f (Set.Ioo a b) :=
    (pair_continuous hw P P).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[(volume : Measure ℝ).restrict (Set.Ioo a b)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change 0 ≤ w x * P.eval x * P.eval x
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (positive x hx).le (sq_nonneg _)
  have hroots : ∀ᵐ x ∂(volume : Measure ℝ), P.eval x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, Polynomial.IsRoot] using (finite_setOfPred_isRoot hP).measure_zero (μ := volume)
  have hs : (Function.support f ∩ Set.Ioo a b : Set ℝ) =ᵐ[volume] Set.Ioo a b := by
    filter_upwards [hroots] with x hx
    exact ⟨And.right, fun hi => ⟨mul_ne_zero (mul_ne_zero (positive x hi).ne' hx) hx, hi⟩⟩
  change 0 < ∫ x in Set.Icc a b, f x
  rw [integral_Icc_eq_integral_Ioo, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint, measure_congr hs]
  exact (Measure.measure_Ioo_pos _).mpr hab

private theorem family_up_to (hw : Continuous w) (hab : a < b) (positive : ∀ x ∈ Set.Ioo a b, 0 < w x)
    (n : ℕ) :
    (orthoFamily w a b n).natDegree = n ∧ 0 < (orthoFamily w a b n).coeff n ∧
      ∀ j ≤ n, polyPair w a b (orthoFamily w a b n) (orthoFamily w a b j) = if n = j then 1 else 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let p := orthoFamily w a b
    let mon : Polynomial ℝ := X ^ n
    let terms (i : Fin n) := polyPair w a b mon (p i) • p i
    let q := mon - ∑ i, terms i
    have hsum (m : ℕ) (hm : n ≤ m) : (∑ i, terms i).coeff m = 0 := by
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      have deg : (p i).natDegree < m := by
        change (orthoFamily w a b i).natDegree < m
        rw [(ih i i.isLt).1]
        exact i.isLt.trans_le hm
      simp only [terms, AddMonoidAlgebra.coeff_smul_apply, coeff_eq_zero_of_natDegree_lt deg, smul_zero]
    have hcoeff : q.coeff n = 1 := by
      change (mon - ∑ i, terms i).coeff n = 1
      rw [coeff_sub, hsum n le_rfl, sub_zero]
      exact coeff_X_pow_self _
    have q_ne : q ≠ 0 := by
      intro hz
      simp [hz] at hcoeff
    have hnorm := pair_pos hw hab positive q q_ne
    let scale := (Real.sqrt (polyPair w a b q q))⁻¹
    have scale_pos : 0 < scale := inv_pos.mpr (Real.sqrt_pos.mpr hnorm)
    have form : p n = scale • q := by
      unfold p
      rw [orthoFamily]
    have coeff_n : 0 < (p n).coeff n := by
      rw [form, AddMonoidAlgebra.coeff_smul_apply, hcoeff, smul_eq_mul, mul_one]
      exact scale_pos
    have degree : (p n).natDegree = n := by
      refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) coeff_n.ne'
      intro m hm
      rw [form, AddMonoidAlgebra.coeff_smul_apply]
      change scale • (mon - ∑ i, terms i).coeff m = 0
      rw [coeff_sub, hsum m hm.le, sub_zero]
      simp only [mon, coeff_X_pow, ite_eq_right hm.ne', smul_zero]
    have ortho (i j : Fin n) : polyPair w a b (p i) (p j) = if i = j then 1 else 0 := by
      by_cases h : (j : ℕ) ≤ i
      · simpa only [p, Fin.ext_iff] using (ih i i.isLt).2.2 j h
      · rw [pair_comm (p i) (p j)]
        simpa only [p, Fin.ext_iff, eq_comm] using (ih j j.isLt).2.2 i (le_of_lt (lt_of_not_ge h))
    have q_ortho (j : Fin n) : polyPair w a b q (p j) = 0 := by
      change polyPair w a b (mon - ∑ i, terms i) (p j) = 0
      rw [pair_sub hw, pair_sum hw]
      simp only [terms, pair_smul, ortho, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, sub_self]
    refine ⟨degree, coeff_n, fun j hj => ?_⟩
    change polyPair w a b (p n) (p j) = if n = j then 1 else 0
    rcases lt_or_eq_of_le hj with h | rfl
    · rw [ite_eq_right h.ne', form, pair_smul, q_ortho ⟨j, h⟩, mul_zero]
    · rw [ite_eq_left rfl, form, pair_smul, pair_comm q (scale • q), pair_smul]
      change (Real.sqrt (polyPair w a b q q))⁻¹ *
        ((Real.sqrt (polyPair w a b q q))⁻¹ * polyPair w a b q q) = 1
      rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt hnorm.le, inv_mul_cancel₀ hnorm.ne']

/-- The paper's Gram–Schmidt family has the prescribed degree and leading
sign, and is orthonormal for any continuous weight positive in the interval. -/
theorem orthoFamily_spec (hw : Continuous w) (hab : a < b) (positive : ∀ x ∈ Set.Ioo a b, 0 < w x) :
    (∀ n, (orthoFamily w a b n).natDegree = n ∧ 0 < (orthoFamily w a b n).coeff n) ∧
      ∀ i j, polyPair w a b (orthoFamily w a b i) (orthoFamily w a b j) = if i = j then 1 else 0 := by
  have h := family_up_to hw hab positive
  refine ⟨fun n => ⟨(h n).1, (h n).2.1⟩, fun i j => ?_⟩
  rcases le_total j i with hj | hi
  · exact (h i).2.2 j hj
  · rw [pair_comm, (h j).2.2 i hi]
    simp only [eq_comm]

theorem orthoFamily_eval {n : ℕ} (h : (orthoFamily w a b n).natDegree = n) (x : ℝ) :
    ∑ i ∈ Finset.range (n+1), (orthoFamily w a b n).coeff i * x^i = (orthoFamily w a b n).eval x := by
  exact (eval_eq_sum_range' (h.trans_lt (Nat.lt_succ_self n)) x).symm

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
