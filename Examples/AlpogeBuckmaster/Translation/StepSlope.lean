import Translation.StepShape

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
noncomputable section

theorem closed_cell (w : (certificate n d).witness) (j : Fin (n+2)) (t : ℝ)
    (hl : knotTable n d w.val (vecCoord j.castSucc) ≤ t)
    (hu : t ≤ knotTable n d w.val (vecCoord j.succ)) :
    (decode n d w.val).eval t = ((decode n d w.val).piece j.val).eval t := by
  rcases hu.lt_or_eq with h|h
  · exact eval_on_cell w j t hl h
  subst t
  induction j using Fin.lastCases with
  | last => exact eval_final_cell w _ hl
  | cast i =>
    let k := fun j : Fin (n+3) => knotTable n d w.val (vecCoord j)
    have ord : k i.succ.castSucc < k i.succ.succ := (knot_geometry w).2.2.2 Fin.castSucc_lt_succ
    have right := eval_on_cell w i.succ _ le_rfl ord
    refine right.trans ?_
    have eq := join_rows w i 0 (by decide)
    rw [piece_eval,piece_eval]
    simp only [jetValue,Nat.descFactorial_zero,Nat.cast_one,one_mul,Nat.sub_zero] at eq
    exact eq.symm

private theorem telescope (f : Fin (m+1) → ℝ) :
    (∑ j : Fin m, (f j.succ-f j.castSucc)) = f (Fin.last m)-f 0 := by
  rw [Finset.sum_sub_distrib]
  linarith [Fin.sum_univ_succ f,Fin.sum_univ_castSucc f]

/-- The scaled-slope output evaluates the paper's decoded step polynomial at
the same chart coordinate used in the phase integral. -/
theorem evaluate_stepValue (w : (certificate n d).witness) (s : ℝ) (o : Coord []) :
    let t := Real.sqrt s / (Real.sqrt s+chartLength (n:=n) (d:=d) w.val)
    ((evaluate n d).eval (.cons w.val (.cons (fun _ => s) .nil))).get (.next .here) o =
      (decode n d w.val).eval t := by
  intro t
  let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
  let S := decode n d w.val
  let cap := fun j => min (k j) t
  let F := fun j => S.eval (cap j)
  obtain ⟨hL,h0,h1,mon⟩ := knot_geometry w
  change k 0 = 0 at h0
  change k (Fin.last _) = 1 at h1
  change StrictMono k at mon
  have ht : 0 ≤ t := div_nonneg (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hL.le)
  have ht1 : t < 1 := (div_lt_one (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hL)).2 (by linarith)
  have delta (j : Fin (n+2)) :
      F j.succ-F j.castSucc =
        (S.piece j.val).eval (max (k j.castSucc) (cap j.succ)) - (S.piece j.val).eval (k j.castSucc) := by
    by_cases h : k j.castSucc ≤ t
    · have lo := le_min (mon.monotone j.castSucc_le_succ) h
      have right := closed_cell w j (cap j.succ) lo (min_le_left ..)
      have left := closed_cell w j _ le_rfl (mon.monotone j.castSucc_le_succ)
      change S.eval (cap j.succ) - S.eval (min (k j.castSucc) t) = _
      rw [min_eq_left h,max_eq_right lo,right,left]
    · have hl := le_of_not_ge h
      have hu := hl.trans (mon.monotone j.castSucc_le_succ)
      simp only [F,cap,min_eq_right hl,min_eq_right hu,max_eq_left hl,sub_self]
  have zero : F 0 = 0 := by
    change S.eval (min (k 0) t) = 0
    rw [h0,min_eq_left ht]
    have he := closed_cell w (0 : Fin (n+2)) 0 (by exact h0.le) (by simpa only [← h0] using mon.monotone (Fin.zero_le (0 : Fin (n+2)).succ))
    simpa [S,(end_pieces w).1] using he
  have last : F (Fin.last (n+2)) = S.eval t := by simp only [F,cap,h1,min_eq_right ht1.le]
  have tel := telescope F
  rw [last,zero,sub_zero,Fin.sum_univ_succ,delta 0] at tel
  simp only [Fin.val_zero,show S.piece 0 = 0 from (end_pieces w).1,Polynomial.eval_zero,sub_self,zero_add] at tel
  refine (evaluate_increments w.val s o).trans (Eq.trans ?_ tel)
  apply Finset.sum_congr rfl
  intro i _
  rw [delta i.succ]
  change _ = ((decode n d w.val).piece i.succ.val).eval (clipped n d w.val s i) -
    ((decode n d w.val).piece i.succ.val).eval (lowerKnot n d w.val i)
  simp only [piece_eval,mul_sub,Finset.sum_sub_distrib]

end
end AlpogeBuckmaster.Translation.StepPhase
