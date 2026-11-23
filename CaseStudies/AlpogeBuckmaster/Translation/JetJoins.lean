import PaperDefinitions

namespace AlpogeBuckmaster.Translation.JetSpline
open Breakdown.CertCell.GivenShape Polynomial
noncomputable section

private def correction (n p : ℕ) : Polynomial ℂ :=
  ∑ s ∈ Finset.range (n-p), C ((n-1+s).choose s : ℂ) * X^s

private theorem correction_zero {n p : ℕ} (hp : p < n) :
    (correction n p).eval 0 = 1 := by
  simp [correction, eval_finsetSum, zero_pow_eq, mul_ite, Nat.sub_pos_of_lt hp]

private theorem correction_slope {n : ℕ} (hn : 2 ≤ n) :
    (derivative (correction n 0)).eval 0 = (n : ℂ) := by
  have h1 : 1 < n := by omega
  have term (s : ℕ) :
      (derivative (C ((n-1+s).choose s : ℂ) * X^s)).eval 0 =
        if s = 1 then (n : ℂ) else 0 := by
    cases s with
    | zero => simp
    | succ s =>
      cases s with
      | zero => simp [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      | succ s => simp [derivative_pow]
  simp only [correction, Nat.sub_zero, derivative_sum, eval_finsetSum, term]
  simp [h1]

private theorem unit_zero {n p : ℕ} (hp : p < n) :
    (jetUnit n p).eval 0 = if p = 0 then 1 else 0 := by
  change (C _ * X ^ p * (1-X)^n * correction n p).eval 0 = _
  cases p <;> simp [correction_zero hp]

private theorem unit_slope_zero {n p : ℕ} (hn : 2 ≤ n) (hp : p < n) :
    (derivative (jetUnit n p)).eval 0 = if p = 1 then 1 else 0 := by
  change (derivative (C _ * X ^ p * (1-X)^n * correction n p)).eval 0 = _
  cases p with
  | zero => simp [derivative_mul, derivative_pow, correction_zero hp, correction_slope hn]
  | succ p =>
    cases p <;> simp [derivative_mul, derivative_pow, correction_zero hp]

private theorem unit_one {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    (jetUnit n p).eval 1 = 0 ∧ (derivative (jetUnit n p)).eval 1 = 0 := by
  have h : n ≠ 0 := by omega
  have h' : n-1 ≠ 0 := by omega
  simp [jetUnit, derivative_mul, derivative_pow, h, h']

private theorem left_endpoints {n p : ℕ} (hn : 2 ≤ n) (hp : p < n) {a b : ℝ} (hab : a ≠ b) :
    let P := nodalLeft n p a b
    P.eval (a : ℂ) = (if p=0 then 1 else 0) ∧
    (derivative P).eval (a : ℂ) = (if p=1 then 1 else 0) ∧
    P.eval (b : ℂ) = 0 ∧ (derivative P).eval (b : ℂ) = 0 := by
  have gap : (b : ℂ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  obtain ⟨v,s⟩ := unit_one hn p
  simp only [nodalLeft, derivative_C_mul, derivative_comp, derivative_sub, derivative_X,
    derivative_C, sub_zero, mul_one, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
    Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_inv, sub_self,
    mul_zero, inv_mul_cancel₀ gap, unit_zero hp, unit_slope_zero hn hp, v, s, mul_zero]
  constructor
  · split <;> rename_i h <;> simp [h]
  constructor
  · split <;> rename_i h <;> simp [h, gap]
  · simp

private theorem right_as_left (n p : ℕ) (a b : ℝ) :
    nodalRight n p a b = nodalLeft n p b a := by
  unfold nodalRight nodalLeft
  congr 2
  rw [show a-b = -(b-a) by ring, inv_neg, Complex.ofReal_neg, map_neg]
  ring

private theorem bubble_endpoints {n : ℕ} (hn : 2 ≤ n) (s : ℕ) (a b : ℝ) :
    let P := bubblePoly n s a b
    P.eval (a : ℂ) = 0 ∧ (derivative P).eval (a : ℂ) = 0 ∧
    P.eval (b : ℂ) = 0 ∧ (derivative P).eval (b : ℂ) = 0 := by
  have h : n ≠ 0 := by omega
  have h' : n-1 ≠ 0 := by omega
  simp [bubblePoly, derivative_mul, derivative_pow, h, h']

/-- At a knot, the value and slope read the nodal coefficient of that order. -/
def nodeTrace (q : JetDof) (j : ℕ) (k : Fin 2) : ℂ :=
  if q = .node j k.val then 1 else 0

/-- Both endpoint traces of each paper basis polynomial, in physical coordinates.
The depth assumption supplies a nodal degree of freedom for the first derivative. -/
theorem dofPoly_endpoints (A : JetAxis) (i : ℕ) (q : JetDof) (k : Fin 2)
    (depth : 2 ≤ A.depth) (gap : A.breaks.getD i 0 ≠ A.breaks.getD (i+1) 0) :
    let P := derivative^[k.val] (A.dofPoly i q)
    P.eval (A.breaks.getD i 0 : ℂ) = nodeTrace q i k ∧
      P.eval (A.breaks.getD (i+1) 0 : ℂ) = nodeTrace q (i+1) k := by
  cases q with
  | node j p =>
    by_cases hp : p < A.depth
    · have L := left_endpoints depth hp gap
      have R := left_endpoints depth hp gap.symm
      dsimp only at L R
      simp only [List.getD] at L R
      by_cases hl : j = i
      · subst j
        fin_cases k <;> simp [JetAxis.dofPoly, hp, nodeTrace, L.1, L.2.1, L.2.2.1, L.2.2.2]
      · by_cases hr : j = i+1
        · subst j
          fin_cases k <;> simp [JetAxis.dofPoly, hp, right_as_left, nodeTrace,
            R.1, R.2.1, R.2.2.1, R.2.2.2]
        · fin_cases k <;> simp [JetAxis.dofPoly, hp, hl, hr, nodeTrace]
    · have hk : p ≠ k.val := by have := k.isLt; omega
      simp only [JetAxis.dofPoly, ite_eq_right hp]
      fin_cases k <;> simp_all [nodeTrace]
  | bubble j s =>
    obtain ⟨v,d,v',d'⟩ := bubble_endpoints depth s (A.breaks.getD i 0) (A.breaks.getD (i+1) 0)
    simp only [List.getD] at v d v' d'
    by_cases h : j = i ∧ s < A.bubbleCount <;>
      fin_cases k <;> simp [JetAxis.dofPoly, h, nodeTrace, v, d, v', d']

/-- Adjacent cells give identical physical values and first derivatives at the join. -/
theorem dofPoly_join (A : JetAxis) (i : ℕ) (q : JetDof) (k : Fin 2) (depth : 2 ≤ A.depth)
    (hl : A.breaks.getD i 0 ≠ A.breaks.getD (i+1) 0)
    (hr : A.breaks.getD (i+1) 0 ≠ A.breaks.getD (i+2) 0) :
    (derivative^[k.val] (A.dofPoly i q)).eval (A.breaks.getD (i+1) 0 : ℂ) =
      (derivative^[k.val] (A.dofPoly (i+1) q)).eval (A.breaks.getD (i+1) 0 : ℂ) :=
  (dofPoly_endpoints A i q k depth hl).2.trans (dofPoly_endpoints A (i+1) q k depth hr).1.symm

end
end AlpogeBuckmaster.Translation.JetSpline
