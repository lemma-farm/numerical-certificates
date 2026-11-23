import Certificate.ScaledJet
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ScaledJet
open NumericalCertificates Polynomial Breakdown.CertCell.GivenShape

private theorem shiftedCoeff_eq (p q s : ℕ) :
    (shiftedCoeff p q s : ℝ) =
      (((X - 1 : Polynomial ℝ)^p) * (X + 1)^q).coeff s := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have translate : (X - 1 : Polynomial ℝ) = X + C (-1) := by simp [sub_eq_add_neg]
  simp only [shiftedCoeff, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, translate, coeff_X_add_C_pow, coeff_X_add_one_pow]

/-- Exact evaluation of the rational coefficient emitted by the checker. -/
theorem jacobiCoeff_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (α j s : ℕ) :
    (jacobiCoeff α j s).eval env = (symmetricJacobi α j).coeff s := by
  change ((((1 : ℤ) : ℝ) / ((2 : ℤ) : ℝ))^j) * (jacobiNumerator α j s : ℝ) = _
  simp only [Int.cast_one, Int.cast_ofNat, one_div, jacobiNumerator, Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, shiftedCoeff_eq, symmetricJacobi, mul_assoc, coeff_C_mul, finsetSum_coeff]

end AlpogeBuckmaster.Translation.ScaledJet
