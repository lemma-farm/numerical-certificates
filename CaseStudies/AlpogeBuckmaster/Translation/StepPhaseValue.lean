import Translation.StepEndPieces

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation MeasureTheory Set
noncomputable section

private theorem adjacent (a : Fin (m+1) → ℝ) (f : ℝ → ℝ)
    (h : ∀ i : Fin m, IntervalIntegrable f volume (a i.castSucc) (a i.succ)) :
    (∑ i : Fin m, ∫ r in a i.castSucc..a i.succ, f r) =
      ∫ r in a 0..a (Fin.last m), f r := by
  let b (j : ℕ) := a ⟨min j m, Nat.lt_succ_of_le (min_le_right ..)⟩
  have eq (i : Fin (m+1)) : b i.val = a i := by
    unfold b
    apply congrArg a
    exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
  have h' (j : ℕ) (hj : j < m) := h (⟨j,hj⟩ : Fin m)
  have good (j : ℕ) (hj : j < m) : IntervalIntegrable f volume (b j) (b (j+1)) := by
    simpa only [← eq,Fin.val_castSucc,Fin.val_succ,Fin.val_last,Fin.val_zero] using h' j hj
  have result := intervalIntegral.sum_integral_adjacent_intervals good
  rw [← Fin.sum_univ_eq_sum_range] at result
  simpa only [← eq,Fin.val_castSucc,Fin.val_succ,Fin.val_last,Fin.val_zero] using result

private theorem radius_mono {L : ℝ} (hL : 0 < L) {a b : ℝ} (hab : a ≤ b) (hb : b < 1) :
    chartRadius L a ≤ chartRadius L b := by
  unfold chartRadius
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_le_mul_of_nonneg_left hab hL.le]

private theorem chart_mono {L : ℝ} (hL : 0 < L) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    a/(a+L) < b/(b+L) := by
  apply (div_lt_div_iff₀ (by linarith) (by linarith)).2
  nlinarith [mul_lt_mul_of_pos_right hab hL]

private theorem normalized {L t : ℝ} (hL : 0 < L) (ht : t < 1) :
    chartRadius L t / (chartRadius L t+L) = t := by
  have ha : 1-t ≠ 0 := by linarith
  unfold chartRadius
  have pos : L*t + L*(1-t) ≠ 0 := by nlinarith
  field_simp
  nlinarith

/-- The first result of the DSL evaluator is exactly the paper's single
radial integral, including at zero and on every knot. -/
theorem evaluate_stepPhase (w : (certificate n d).witness) (s : ℝ) (o : Coord []) :
    ((evaluate n d).eval (.cons w.val (.cons (fun _ => s) .nil))).get .here o =
      stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val) s := by
  let L := chartLength (n:=n) (d:=d) w.val
  let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
  let R := Real.sqrt s
  let t := R/(R+L)
  let cap := fun j => min (k j) t
  let a := fun j => chartRadius L (cap j)
  let S := decode n d w.val
  let f := fun r => S.eval (r/(r+L))/r
  let g := fun (j : Fin (n+2)) (r : ℝ) => (S.piece j.val).eval (r/(r+L))/r
  obtain ⟨hL,h0,h1,mon⟩ := knot_geometry w
  change 0 < L at hL
  change k 0 = 0 at h0
  change k (Fin.last _) = 1 at h1
  change StrictMono k at mon
  have hR : 0 ≤ R := Real.sqrt_nonneg s
  have ht : 0 ≤ t := div_nonneg hR (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith : 0 < R+L)).2 (by linarith)
  have hk (i) : 0 ≤ k i := h0 ▸ mon.monotone (Fin.zero_le i)
  have hc (i) : cap i < 1 := (min_le_right ..).trans_lt ht1
  have ha (i) : 0 ≤ a i := div_nonneg (mul_nonneg hL.le (le_min (hk i) ht)) (by linarith [hc i])
  have amon : Monotone a := fun i j h => radius_mono hL (min_le_min_right _ (mon.monotone h)) (hc j)
  have eqcell (j : Fin (n+2)) : EqOn f (g j) (uIoo (a j.castSucc) (a j.succ)) := by
    rw [uIoo_of_le (amon j.castSucc_le_succ)]
    intro r hr
    have left := chart_mono hL (ha _) hr.1
    have right := chart_mono hL ((ha _).trans hr.1.le) hr.2
    rw [show a j.castSucc/(a j.castSucc+L)=cap j.castSucc from normalized hL (hc _)] at left
    rw [show a j.succ/(a j.succ+L)=cap j.succ from normalized hL (hc _)] at right
    have hlow : k j.castSucc ≤ t := by
      by_contra! h
      have hsame : cap j.castSucc = t := min_eq_right h.le
      linarith [min_le_right (k j.succ) t]
    rw [show cap j.castSucc = k j.castSucc from min_eq_left hlow] at left
    exact congrArg (· / r) (eval_on_cell w j _ left.le (right.trans_le (min_le_left ..)))
  have intg (j : Fin (n+2)) : IntervalIntegrable (g j) volume (a j.castSucc) (a j.succ) := by
    by_cases hz : j=0
    · subst j
      have hzero : g 0 = fun _ => 0 := by funext r; simp [g,S,(end_pieces w).1]
      rw [hzero]
      exact intervalIntegrable_const
    by_cases hsame : a j.castSucc = a j.succ
    · rw [hsame]
    have pos : 0 < a j.castSucc := by
      have hj : (0 : Fin (n+3)) < j.castSucc := by change 0 < j.val; exact Nat.pos_of_ne_zero (fun e => hz (Fin.ext e))
      have hp : 0 < k j.castSucc := h0 ▸ mon hj
      have htpos : 0 < t := by
        refine lt_of_le_of_ne ht ?_
        intro e
        apply hsame
        simp [a,cap,← e,min_eq_right (hk _)]
      exact div_pos (mul_pos hL (lt_min hp htpos)) (sub_pos.mpr (hc _))
    apply ContinuousOn.intervalIntegrable
    have pos' (x) (hx : x ∈ uIcc (a j.castSucc) (a j.succ)) : 0 < x := by
      rw [uIcc_of_le (amon j.castSucc_le_succ)] at hx
      exact pos.trans_le hx.1
    have chart : ContinuousOn (fun r : ℝ => r/(r+L)) (uIcc (a j.castSucc) (a j.succ)) :=
      continuous_id.continuousOn.div (continuous_id.add continuous_const).continuousOn
        (fun x hx => (add_pos (pos' x hx) hL).ne')
    exact ((S.piece j.val).continuous.comp_continuousOn chart).div continuous_id.continuousOn
      (fun x hx => (pos' x hx).ne')
  have glue := adjacent a f (fun j => (intervalIntegrable_congr_uIoo (eqcell j)).2 (intg j))
  have a0 : a 0 = 0 := by simp [a,cap,h0,min_eq_left ht,chartRadius]
  have a1 : a (Fin.last (n+2)) = R := by
    change chartRadius L (min (k _) t) = R
    rw [h1,min_eq_right ht1.le]
    unfold chartRadius t
    have hd : R+L ≠ 0 := by linarith
    field_simp
    rw [show R+L-R=L by ring]
    field_simp
  rw [a0,a1] at glue
  refine (evaluate_piece_integrals w s o).trans (Eq.trans ?_ glue)
  conv_rhs => rw [Fin.sum_univ_succ]
  have first := intervalIntegral.integral_congr_uIoo (μ := volume) (eqcell 0)
  have gzero : g 0 = fun _ => 0 := by funext r; simp [g,S,(end_pieces w).1]
  rw [first,gzero,intervalIntegral.integral_zero,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_congr_uIoo (eqcell i.succ)]
  change (∫ r in chartRadius L (k i.succ.castSucc)..chartRadius L (max (k i.succ.castSucc) (min (k i.succ.succ) t)), g i.succ r) = _
  by_cases h : k i.succ.castSucc ≤ t
  · have order := mon.monotone i.succ.castSucc_le_succ
    simp only [a,cap,min_eq_left h,max_eq_right (le_min order h)]
  · have hl := le_of_not_ge h
    have hu := hl.trans (mon.monotone i.succ.castSucc_le_succ)
    simp only [a,cap,min_eq_right hl,min_eq_right hu,max_eq_left hl,intervalIntegral.integral_same]

end
end AlpogeBuckmaster.Translation.StepPhase
