import Certificate.StepSlopeBound
import Translation.StepPhaseDerivative

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
noncomputable section

private theorem bound_entry (w : Tensor (Data n d)) (j : Fin (n+2)) :
    ((slopeBounds n d).eval (.cons w .nil)).get .here (vecCoord j) =
      ∑ p : Fin (d+1), |coefficients n d w (pairCoord j p)| := by
  let gate (a b : Fin (n+2)) : ℝ := ((if (a.val : ℤ)-b.val=0 then 1 else 0 : ℤ) : ℝ)
  have sel (a b : Fin (n+2)) : gate a b = if a=b then 1 else 0 := by
    by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]
  change (∑ u : Coord [n+2,d+1], Real.sqrt ((coefficients n d w u)^2) * gate j (u 0)) = _
  rw [sumMatrix]
  change (∑ a : Fin (n+2), ∑ p : Fin (d+1), Real.sqrt ((coefficients n d w (pairCoord a p))^2) * gate j a) = _
  simp only [sel,Real.sqrt_sq_eq_abs,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_comm]
  simp

/-- At every squared radius at least one of the computed cell bounds encloses
the scaled derivative of the paper's integral. This also covers knots and the origin. -/
theorem scaledSlope_enclosed (w : (certificate n d).witness) (s : ℝ) :
    let t := Real.sqrt s / (Real.sqrt s + chartLength (n:=n) (d:=d) w.val)
    ∃ j : Fin (n+2), knotTable n d w.val (vecCoord j.castSucc) ≤ t ∧
      t ≤ knotTable n d w.val (vecCoord j.succ) ∧ |2*s*deriv (stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val)) s| ≤
      ((slopeBounds n d).eval (.cons w.val .nil)).get .here (vecCoord j) := by
  intro t
  let k (i : Fin (n+3)) := knotTable n d w.val (vecCoord i)
  let L := chartLength (n:=n) (d:=d) w.val
  let o : Coord [] := fun i => Fin.elim0 i
  obtain ⟨hL,h0,h1,mono⟩ := knot_geometry w
  change 0 < L at hL
  change k 0 = 0 at h0
  change k (Fin.last _) = 1 at h1
  change StrictMono k at mono
  have den := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg s) hL
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) den.le
  have ht1 : t ≤ 1 := ((div_lt_one den).2 (by linarith)).le
  have cover (i : Fin (n+3)) (hi : t ≤ k i) : ∃ j : Fin (n+2), k j.castSucc ≤ t ∧ t ≤ k j.succ := by
    induction i using Fin.induction with
    | zero =>
      refine ⟨0,?_,hi.trans (mono.monotone (Fin.zero_le _))⟩
      change k 0 ≤ t
      rwa [h0]
    | succ j ih =>
      by_cases h : t ≤ k j.castSucc
      · exact ih h
      · exact ⟨j,le_of_not_ge h,hi⟩
  obtain ⟨j,hj,hj'⟩ := cover (Fin.last _) (h1 ▸ ht1)
  refine ⟨j,hj,hj',?_⟩
  rw [← evaluate_scaledDerivative w s o,evaluate_stepValue,closed_cell w j t hj hj',piece_eval,bound_entry]
  calc
    _ ≤ ∑ p : Fin (d+1), |coefficients n d w.val (pairCoord j p) * t^p.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun p _ => by
      rw [abs_mul,abs_pow,abs_of_nonneg ht]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht ht1)

/-- A uniform bound for all squared radii, computed from the one finite table. -/
theorem scaledSlope_le_max (w : (certificate n d).witness) (s : ℝ) :
    |2*s*deriv (stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val)) s| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n+2) =>
        ((slopeBounds n d).eval (.cons w.val .nil)).get .here (vecCoord j)) := by
  obtain ⟨j,_,_,bound⟩ := scaledSlope_enclosed w s
  exact bound.trans (Finset.le_sup' (fun j : Fin (n+2) =>
    ((slopeBounds n d).eval (.cons w.val .nil)).get .here (vecCoord j)) (Finset.mem_univ j))

end
end AlpogeBuckmaster.Translation.StepPhase
