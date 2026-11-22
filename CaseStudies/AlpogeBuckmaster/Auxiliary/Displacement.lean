import Auxiliary.RadialBudget
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

private def axis : Fin 3 ≃ Coord [3] where
  toFun := vecCoord
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by funext a; exact Fin.cases rfl (fun b => Fin.elim0 b) a

theorem normSq_eval (v : Slot Γ (Vec 3)) (env : Tuple Tensor Γ) (x : Space3)
    (hx : ∀ u, env.get v u = x (u 0)) (o : Coord []) :
    (normSq v).eval env o = ‖x‖^2 := by
  change (∑ u : Coord [3], (env.get v u)^2) = _
  rw [← axis.sum_comp]
  simp only [hx]
  change (∑ i, (x i)^2) = _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp

private def gate (i j : Fin 3) : ℝ := ((if (i.val : ℤ)-j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin 3) : gate i j = if i = j then 1 else 0 := by
  by_cases e : i = j
  · simp [gate,e]
  · simp [gate,sub_eq_zero,e,show i.val ≠ j.val from fun h => e (Fin.ext h)]

/-- Evaluation of the exact DSL step used by the shifted endpoint. -/
theorem displacementStep_eval (seed : Slot Γ (Vec 3)) (sq radius : Slot Γ R0)
    (env : Tuple Tensor Γ) (x : Space3) (d : ℝ)
    (hx : ∀ u, env.get seed u = x (u 0))
    (hn : ∀ u, env.get sq u = ‖x‖^2) (hd : ∀ u, env.get radius u = d) (i : Fin 3) :
    (displacementStep seed sq radius).eval env (vecCoord i) = displacement d x i := by
  let mx : ℝ → ℝ := fun t => (1+t+Real.sqrt ((1-t)^2))/2
  change (∑ u : Coord [3], ∑ s : Coord [], ∑ r : Coord [],
    env.get radius r * env.get seed u / mx (Real.sqrt (env.get sq s)) * gate i (u 0)) = _
  rw [← axis.sum_comp]
  simp only [hx,hn,hd,Real.sqrt_sq (norm_nonneg _)]
  have hm : mx ‖x‖ = max 1 ‖x‖ := by
    dsimp [mx]
    rw [Real.sqrt_sq_eq_abs]
    rcases le_total 1 ‖x‖ with h|h
    · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring
  simp [Coord, axis, vecCoord, gate_eq, hm, mul_ite, displacement, div_eq_mul_inv]
  ring

/-- Compose the two certificate instructions in their actual environment.
Only the seed and radius are inputs; the squared norm comes from the first instruction. -/
theorem displacement_after_normSq (seed : Slot Γ (Vec 3)) (radius : Slot Γ R0)
    (env : Tuple Tensor Γ) (x : Space3) (d : ℝ)
    (hx : ∀ u, env.get seed u = x (u 0)) (hd : ∀ u, env.get radius u = d) (i : Fin 3) :
    (displacementStep (.next seed) .here (.next radius)).eval
      (.cons ((normSq seed).eval env) env) (vecCoord i) = displacement d x i :=
  displacementStep_eval (.next seed) .here (.next radius) (.cons ((normSq seed).eval env) env) x d hx (normSq_eval seed env x hx) hd i

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
