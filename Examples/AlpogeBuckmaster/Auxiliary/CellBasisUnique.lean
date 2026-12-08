import Auxiliary.CellCalculusBases

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open Polynomial Breakdown.CellCert.Reduction
open private pair_comm pair_sub pair_smul from Auxiliary.CellCalculusBases

variable {w : ℝ → ℝ} {a b : ℝ}

private theorem eq_zero_of_orthogonal_below (hw : Continuous w) {count : ℕ}
    (P : Fin count → Polynomial ℝ) (hdegree : ∀ j, (P j).natDegree = j)
    (hleading : ∀ j, 0 < (P j).coeff j)
    (hpair : ∀ i j, polyPair w a b (P i) (P j) = if i = j then 1 else 0)
    (n : ℕ) (hn : n ≤ count) (R : Polynomial ℝ)
    (hcoeff : ∀ k ≥ n, R.coeff k = 0)
    (hortho : ∀ j : Fin count, (j : ℕ) < n → polyPair w a b R (P j) = 0) : R = 0 := by
  induction n generalizing R with
  | zero =>
    ext k
    simpa using hcoeff k (Nat.zero_le k)
  | succ n ih =>
    let i : Fin count := ⟨n, Nat.lt_of_succ_le hn⟩
    let c := R.coeff n / (P i).coeff n
    have cancel : c * (P i).coeff n = R.coeff n :=
      div_mul_cancel₀ _ (hleading i).ne'
    have hR : R - c • P i = 0 := by
      apply ih (Nat.le_of_succ_le hn)
      · intro k hk
        rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hk with rfl | hlt
        · rw [cancel, sub_self]
        · rw [hcoeff k hlt, coeff_eq_zero_of_natDegree_lt (by rw [hdegree]; exact hlt),
            mul_zero, sub_zero]
      · intro j hj
        have hij : i ≠ j := Fin.ne_of_gt hj
        rw [pair_sub hw, pair_smul, hortho j (Nat.lt_succ_of_lt hj), hpair, ite_eq_right hij,
          mul_zero, sub_zero]
    have hreconstruct : R = c • P i := sub_eq_zero.mp hR
    have hc := hortho i (Nat.lt_succ_self n)
    rw [hreconstruct, pair_smul, hpair, ite_eq_left rfl, mul_one] at hc
    simp [hreconstruct, hc]

/-- A finite orthonormal polynomial family with successive degrees and positive leading
coefficients agrees with the paper's Gram–Schmidt family on every available index. -/
theorem orthoFamily_unique (hw : Continuous w) (hab : a < b)
    (positive : ∀ x ∈ Set.Ioo a b, 0 < w x) {count : ℕ}
    (P : Fin count → Polynomial ℝ) (hdegree : ∀ j, (P j).natDegree = j)
    (hleading : ∀ j, 0 < (P j).coeff j)
    (hpair : ∀ i j, polyPair w a b (P i) (P j) = if i = j then 1 else 0)
    (j : Fin count) : P j = orthoFamily w a b j := by
  let Q := orthoFamily w a b
  obtain ⟨hQ, hQpair⟩ := orthoFamily_spec hw hab positive
  change P j = Q j
  suffices ∀ n : ℕ, ∀ hn : n < count, P ⟨n, hn⟩ = Q n from this j j.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let i : Fin count := ⟨n, hn⟩
    let c := (P i).coeff n / (Q n).coeff n
    have hpos : 0 < c := div_pos (hleading i) (hQ n).2
    -- Cancel the leading coefficient so the difference lies in the span of earlier rows.
    have heq : P i = c • Q n := by
      apply sub_eq_zero.mp
      apply eq_zero_of_orthogonal_below hw P hdegree hleading hpair n hn.le
      · intro k hk
        rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le hk with rfl | hlt
        · rw [show c * (Q n).coeff n = (P i).coeff n from
            div_mul_cancel₀ _ (hQ n).2.ne', sub_self]
        · rw [coeff_eq_zero_of_natDegree_lt (by rw [hdegree]; exact hlt),
            coeff_eq_zero_of_natDegree_lt (by rw [(hQ n).1]; exact hlt), mul_zero, sub_zero]
      · intro k hk
        have hik : i ≠ k := Fin.ne_of_gt hk
        rw [pair_sub hw, hpair, ite_eq_right hik, pair_smul, show P k = Q k from ih k hk k.isLt,
          hQpair, ite_eq_right (Nat.ne_of_gt hk), mul_zero, sub_zero]
    have hnorm := hpair i i
    rw [heq, pair_smul, pair_comm (Q n) (c • Q n), pair_smul, hQpair, ite_eq_left rfl, mul_one,
      ite_eq_left rfl] at hnorm
    have hc : c = 1 :=
      (mul_self_inj_of_nonneg hpos.le zero_le_one).mp (by simpa using hnorm)
    simpa only [hc, one_smul] using heq

end AlpogeBuckmaster.Translation.CellCalculusLayout
