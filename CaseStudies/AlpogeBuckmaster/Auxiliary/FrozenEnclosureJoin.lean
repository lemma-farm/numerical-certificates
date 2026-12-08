import Certificate.FrozenEnclosureCandidate
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
open NumericalCertificates RealNode
noncomputable section

private def gate (i j : Fin n) : ℝ :=
  ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

private theorem padPrefix_eval (a : Slot Γ (Vec m)) (env : Tuple Tensor Γ)
    (fits : m ≤ width) (i : Fin m) :
    (padPrefix width a).eval env (vecCoord (i.castLE fits)) =
      env.get a (vecCoord i) :=
  sum_delta_vector_fin (env.get a) i

private theorem padSuffix_prefix (b : Slot Γ (Vec n)) (env : Tuple Tensor Γ)
    (fits : m ≤ width) (i : Fin m) :
    (padSuffix width m b).eval env (vecCoord (i.castLE fits)) = 0 := by
  change (∑ u : Coord [n],
    ((if (m : ℤ) + (u 0).val - i.val = 0 then 1 else 0 : ℤ) : ℝ) * env.get b u) = _
  have miss (u : Coord [n]) : (m : ℤ) + (u 0).val - i.val ≠ 0 := by
    have hi := i.isLt
    omega
  simp only [miss, ite_false, Int.cast_zero, zero_mul, Finset.sum_const_zero]

private theorem addVectors_eval (a b : Slot Γ (Vec n)) (env : Tuple Tensor Γ) (i : Fin n) :
    (addVectors a b).eval env (vecCoord i) = env.get a (vecCoord i) + env.get b (vecCoord i) := by
  change (∑ u : Coord [n], ∑ v : Coord [n],
    (env.get a u + env.get b v) * gate i (u 0) * gate i (v 0)) = _
  simp_rw [sumVector]
  change (∑ j : Fin n, ∑ k : Fin n,
    (env.get a (vecCoord j) + env.get b (vecCoord k)) * gate i j * gate i k) = _
  simp [gate_eq, mul_ite]

/-- Appending the frozen block preserves every entry of the shared prefix. -/
theorem join_prefix (m n width : ℕ) (fits : m ≤ width)
    (a : Tensor (Vec m)) (b : Tensor (Vec n)) (i : Fin m) :
    ((join m n width).eval (.cons a (.cons b .nil))).get .here
      (vecCoord (i.castLE fits)) = a (vecCoord i) := by
  let inputs : Tuple Tensor [Vec m, Vec n] := .cons a (.cons b .nil)
  let lo := (padPrefix width (.here : Slot [Vec m, Vec n] _)).eval inputs
  let hi := (padSuffix width m (.next (.next .here) : Slot (Vec width :: [Vec m, Vec n]) _)).eval
    (.cons lo inputs)
  change (addVectors (.next .here) .here).eval (.cons hi (.cons lo inputs))
    (vecCoord (i.castLE fits)) = _
  rw [addVectors_eval]
  change lo (vecCoord (i.castLE fits)) +
    hi (vecCoord (i.castLE fits)) = _
  simp only [lo, hi, inputs, padPrefix_eval, padSuffix_prefix, add_zero, Tuple.get]

end
end AlpogeBuckmaster.Translation.FrozenEnclosureCandidate
