import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace NonUniqueEuler.Verify

theorem foldl_add_range (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

end NonUniqueEuler.Verify
