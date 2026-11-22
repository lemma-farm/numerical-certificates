import Auxiliary.StepIntegral
import Mathlib.Algebra.Polynomial.Derivative

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Polynomial
noncomputable section

def jetValue (o p : ℕ) (x : ℝ) := (p.descFactorial o : ℝ)*x^(p-o)

private theorem jet_eval (env : ∀ {a}, V a → Scalar a) (p : Expr V .int) (x : Expr V .real)
    (m o : ℕ) (hp : p.eval env = (m : ℤ)) (ho : o ≤ 2) :
    (jet o p x).eval env = jetValue o m (x.eval env) := by
  interval_cases o
  · change (1 : ℝ) * (x.eval env) ^ ((p.eval env)-0).toNat = _
    simp [hp,jetValue]
  · change (((1 : ℤ)*(p.eval env-0) : ℤ) : ℝ) * (x.eval env)^((p.eval env)-1).toNat = _
    simp [hp,jetValue]
  · change (((1 : ℤ)*(p.eval env-0)*(p.eval env-1) : ℤ) : ℝ) * (x.eval env)^((p.eval env)-2).toNat = _
    cases m with
    | zero => simp [hp,jetValue]
    | succ m =>
      simp [hp,jetValue,Nat.descFactorial_succ]
      have e : (-1 + (m:ℤ)).toNat = m-1 := by omega
      ring_nf
      rw [e]

theorem monomial_jet (a x : ℝ) (p o : ℕ) :
    (derivative^[o] (monomial p a)).eval x = a * jetValue o p x := by
  have it (m : ℕ) : derivative^[m] (monomial p a) =
      monomial (p-m) (a*(p.descFactorial m : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply',ih,derivative_monomial,Nat.descFactorial_succ,Nat.cast_mul]
      congr 1
      ring
  rw [it,eval_monomial]
  unfold jetValue
  ring

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)
private theorem gate_fin (a b : Fin k) : gate a.val b.val = if a=b then 1 else 0 := by
  by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]

private theorem join_eval (c : Slot Γ (Mat (n+2) (d+1))) (k : Slot Γ (Vec (n+3)))
    (env : Tuple Tensor Γ) (i : Fin (n+1)) (o : ℕ) (ho : o ≤ 2) :
    (joinDiff c k o).eval env (vecCoord i) =
      (∑ p : Fin (d+1), env.get c (pairCoord i.castSucc p) * jetValue o p.val (env.get k (vecCoord i.succ.castSucc))) -
      ∑ p : Fin (d+1), env.get c (pairCoord i.succ p) * jetValue o p.val (env.get k (vecCoord i.succ.castSucc)) := by
  let term (u : Coord [n+2,d+1]) (v : Coord [n+3]) :=
    gate (v 0).val i.succ.castSucc.val *
      (gate (u 0).val i.castSucc.val - gate (u 0).val i.succ.val) *
      env.get c u * jetValue o (u 1).val (env.get k v)
  trans ∑ u : Coord [n+2,d+1], ∑ v : Coord [n+3], term u v
  · change (∑ u : Coord [n+2,d+1], ∑ v : Coord [n+3], _) = _
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    change gate (v 0).val ((i.val : ℤ)+1) * (gate (u 0).val i.val-gate (u 0).val ((i.val : ℤ)+1)) *
      env.get c u * ((jet o _ _).eval _) = _
    rw [jet_eval _ _ _ (u 1).val o rfl ho]
    rw [show (i.val : ℤ)+1 = (i.succ.val : ℤ) by change _ = ((i.val+1 : ℕ) : ℤ); omega]
    rfl
  · simp_rw [sumMatrix,sumVector]
    change (∑ a : Fin (n+2), ∑ p : Fin (d+1), ∑ h : Fin (n+3),
      gate h.val i.succ.castSucc.val * (gate a.val i.castSucc.val-gate a.val i.succ.val) *
      env.get c (pairCoord a p) * jetValue o p.val (env.get k (vecCoord h))) = _
    simp_rw [gate_fin]
    simp [ite_mul,sub_mul,Finset.sum_sub_distrib]

private theorem check_eval (v : Slot Γ (Vec m)) (slack : Slot Γ R0) (env : Tuple Tensor Γ)
    (i : Fin m) (ε : ℝ) (he : env.get slack = fun _ => ε) :
    (joinCheck v slack).eval env (vecCoord i) = ε - |env.get v (vecCoord i)| := by
  change (∑ u : Coord [m], ∑ z : Coord [],
    (env.get slack z - Real.sqrt ((env.get v u)^2))*gate i.val (u 0).val) = _
  rw [he,sumVector]
  change (∑ j : Fin m, ∑ _ : Coord [], (ε-Real.sqrt ((env.get v (vecCoord j))^2))*gate i.val j.val) = _
  simp [gate_fin,mul_ite,Coord,Real.sqrt_sq_eq_abs]

attribute [local irreducible] Step.eval

private theorem join_margin (w : (certificate n d).witness) (i : Fin (n+1)) (o : ℕ) (ho : o ≤ 2)
    (ε : ℝ) (he : 0 < ε) :
    let x := knotTable n d w.val (vecCoord i.succ.castSucc)
    0 < ε - |(∑ p : Fin (d+1), coefficients n d w.val (pairCoord i.castSucc p)*jetValue o p.val x) -
      ∑ p : Fin (d+1), coefficients n d w.val (pairCoord i.succ p)*jetValue o p.val x| := by
  intro x
  have pass := w.property (.cons (fun _ => ε) .nil) ⟨fun _ => he,trivial⟩
  interval_cases o
  case' «0» => have h := pass.2.2.2.2.2.2.1 (vecCoord i)
  case' «1» => have h := pass.2.2.2.2.2.2.2.1 (vecCoord i)
  case' «2» => have h := pass.2.2.2.2.2.2.2.2.1 (vecCoord i)
  all_goals
    conv at h => rhs; whnf
    erw [check_eval (ε := ε)] at h
    · conv at h => rhs; rhs; arg 1; whnf
      erw [join_eval] at h
      · with_unfolding_all exact h
      · decide
    · rfl

/-- The three positive-slack residuals enforce coincidence of the values,
first derivatives and second derivatives of adjacent coefficient rows. -/
theorem join_rows (w : (certificate n d).witness) (i : Fin (n+1)) (o : ℕ) (ho : o ≤ 2) :
    let x := knotTable n d w.val (vecCoord i.succ.castSucc)
    (∑ p : Fin (d+1), coefficients n d w.val (pairCoord i.castSucc p)*jetValue o p.val x) =
      ∑ p : Fin (d+1), coefficients n d w.val (pairCoord i.succ p)*jetValue o p.val x := by
  intro x
  apply sub_eq_zero.mp
  by_contra hn
  have h := join_margin w i o ho _ (abs_pos.mpr hn)
  change 0 < |(_ : ℝ)| - |(_ : ℝ)| at h
  dsimp only [x] at h
  simp only [sub_self,lt_self_iff_false] at h

end
end AlpogeBuckmaster.Translation.StepPhase
