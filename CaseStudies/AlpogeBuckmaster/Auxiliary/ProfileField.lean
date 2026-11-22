import Certificate.ProfileField

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode ProfileKey

theorem before_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (idx : Expr V .int)
    {cut size : Nat} (hc : cut ≤ size) (h0 : 0 ≤ idx.eval env) (hi : idx.eval env < (size : ℤ)) :
    (before idx cut size).eval env = (if idx.eval env < (cut : ℤ) then 1 else 0) := by
  let i : ℤ := idx.eval env
  change (if (i + (size : ℤ) - (cut : ℤ)) / (size : ℤ) = 0 then (1 : ℤ) else 0) =
    (if i < cut then 1 else 0)
  change (0 : ℤ) ≤ i at h0
  change i < (size : ℤ) at hi
  have hs : 0 < (size : ℤ) := lt_of_le_of_lt h0 hi
  have hcut : (cut : ℤ) ≤ (size : ℤ) := by exact_mod_cast hc
  have hn : 0 ≤ i + size - cut := by omega
  have test : (i + size - cut) / (size : ℤ) = 0 ↔ i < cut := by
    constructor
    · intro h
      have lt : (i + size - cut) / (size : ℤ) < 1 := by omega
      have := (Int.ediv_lt_iff_lt_mul hs).mp lt
      omega
    · intro h
      exact Int.ediv_eq_zero_of_lt hn (by omega)
  simp only [test]

end AlpogeBuckmaster.Translation.ProfileField
