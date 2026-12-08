import Certificate.ScaledReference
import Auxiliary.ScaledJetAxis

namespace AlpogeBuckmaster.Translation.ScaledReference
open NumericalCertificates RealNode
open ScaledJet (indicator indicator_fin)
noncomputable section

private theorem vectorSum (f : Coord [n] → Coord [n] → ℝ) (i j : Fin n) :
    (∑ u : Coord [n], ∑ v : Coord [n], ∑ _ : Coord [],
      f u v * indicator i.val (u 0).val * indicator j.val (v 0).val) = f (vecCoord i) (vecCoord j) := by
  simp_rw [sumVector]
  change (∑ a : Fin n, ∑ b : Fin n, ∑ _ : Coord [],
    f (vecCoord a) (vecCoord b) * indicator i.val a.val * indicator j.val b.val) = _
  simp [Coord, indicator_fin, mul_ite]

theorem vectorMargin_eval (a b : Slot Γ (Vec n)) (e : Slot Γ R0) (env : Tuple Tensor Γ)
    (ε : ℝ) (he : env.get e = fun _ => ε) (i : Fin n) :
    (vectorMargin a b e).eval env (vecCoord i) = ε - |env.get a (vecCoord i) - env.get b (vecCoord i)| := by
  change (∑ u : Coord [n], ∑ v : Coord [n], ∑ z : Coord [],
    (env.get e z - Real.sqrt ((env.get a u-env.get b v)^2)) *
      indicator i.val (u 0).val * indicator i.val (v 0).val) = _
  rw [he]
  simpa only [Real.sqrt_sq_eq_abs] using vectorSum
    (fun u v => ε - |env.get a u - env.get b v|) i i

theorem scalesMargin_eval (v : Slot Γ (Vec (n+1))) (e : Slot Γ R0) (env : Tuple Tensor Γ)
    (ε : ℝ) (he : env.get e = fun _ => ε) (i : Fin (n+1)) :
    (scalesMargin v e true).eval env (vecCoord i) =
      ε - |env.get v (vecCoord i) - env.get v (vecCoord i.rev)| := by
  change (∑ u : Coord [n+1], ∑ w : Coord [n+1], ∑ z : Coord [],
    indicator (w 0).val ((n : ℤ)-i.val) * (env.get e z - Real.sqrt ((env.get v u-env.get v w)^2)) *
      indicator i.val (u 0).val) = _
  have rev : (n : ℤ)-i.val = (i.rev.val : ℤ) := by rw [Fin.val_rev]; omega
  have swap (j : Fin (n+1)) : indicator j.val i.rev.val = indicator i.rev.val j.val := by
    rw [indicator_fin j i.rev, indicator_fin i.rev j]
    by_cases h : j = i.rev <;> simp [h, eq_comm]
  rw [he, rev]
  simp only [Real.sqrt_sq_eq_abs]
  trans ∑ u : Coord [n+1], ∑ w : Coord [n+1], ∑ _ : Coord [],
      (ε - |env.get v u-env.get v w|) * indicator i.val (u 0).val * indicator i.rev.val (w 0).val
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
    rw [swap (w 0)]
    ring
  · exact vectorSum (fun u w => ε - |env.get v u-env.get v w|) i i.rev

theorem coefficientMargin_eval (a b : Slot Γ (ScaledJet.Coefficients t x)) (e : Slot Γ R0)
    (env : Tuple Tensor Γ) (ε : ℝ) (he : env.get e = fun _ => ε)
    (i : Fin t.width) (j : Fin x.width) :
    (coefficientMargin a b e).eval env (pairCoord i j) =
      ε - ‖env.get a (pairCoord i j) - env.get b (pairCoord i j)‖ := by
  let f (u v : Coord [t.width,x.width]) : ℂ := env.get a u - env.get b v
  change (∑ u : Coord [t.width,x.width], ∑ v : Coord [t.width,x.width], ∑ z : Coord [],
    (env.get e z - Real.sqrt ((f u v).re^2 + (f u v).im^2)) *
      indicator i.val (u 0).val * indicator j.val (u 1).val *
      indicator i.val (v 0).val * indicator j.val (v 1).val) = _
  rw [he]
  simp_rw [sumMatrix]
  change (∑ r : Fin t.width, ∑ s : Fin x.width, ∑ p : Fin t.width, ∑ q : Fin x.width, ∑ _ : Coord [],
    (ε - Real.sqrt ((f (pairCoord r s) (pairCoord p q)).re^2 + (f (pairCoord r s) (pairCoord p q)).im^2)) *
      indicator i.val r.val * indicator j.val s.val * indicator i.val p.val * indicator j.val q.val) = _
  simp [Coord, indicator_fin, mul_ite, f, Complex.norm_def, Complex.normSq_apply, sq]

theorem real_eq_of_slack (a b : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 < ε - |a-b|) : a=b := by
  by_contra hn
  have pos := h _ (abs_pos.mpr (sub_ne_zero.mpr hn))
  simp at pos

theorem complex_eq_of_slack (a b : ℂ) (h : ∀ ε : ℝ, 0 < ε → 0 < ε - ‖a-b‖) : a=b := by
  by_contra hn
  have pos := h _ (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
  simp at pos

end
end AlpogeBuckmaster.Translation.ScaledReference
