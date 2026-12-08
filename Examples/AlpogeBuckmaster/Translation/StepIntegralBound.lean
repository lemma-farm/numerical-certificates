import Translation.StepSlopeBound

namespace AlpogeBuckmaster.Translation.StepPhase
open MeasureTheory Set NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
noncomputable section

/-- A sufficient radius inside which the first (zero) chart polynomial applies. -/
def zeroRadius (n d : ℕ) (v : Tensor (Data n d)) :=
  chartLength (n:=n) (d:=d) v * edge n d v

private theorem zero_inside (w : (certificate n d).witness) {r : ℝ} (hr : 0 ≤ r)
    (small : r ≤ zeroRadius n d w.val) :
    (decode n d w.val).eval (r/(r+chartLength (n:=n) (d:=d) w.val)) = 0 := by
  let L := chartLength (n:=n) (d:=d) w.val
  have hL : 0 < L := (knot_geometry w).1
  have he := (isStepProfile w).edge_pos
  have hd := add_pos_of_nonneg_of_pos hr hL
  change r ≤ L * edge n d w.val at small
  have upper : r/(r+L) ≤ edge n d w.val := (div_le_iff₀ hd).2 (by nlinarith [mul_nonneg he.le hr])
  have lower := (knot_geometry w).2.1.le.trans (div_nonneg hr hd.le)
  have h := closed_cell w 0 _ lower upper
  simpa only [Fin.val_zero,(end_pieces w).1,Polynomial.eval_zero] using h

set_option maxHeartbeats 600000 in
/-- Enclose the authors' moving-phase integral directly from the knot, length and
coefficient tables. Only the interval outside the zero core contributes. -/
theorem integral_enclosed (w : (certificate n d).witness) (s : ℝ) :
    let R := Real.sqrt s
    let a := zeroRadius n d w.val
    let M := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (n+2) =>
      ((slopeBounds n d).eval (.cons w.val .nil)).get .here (vecCoord j))
    |stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val) s| ≤ M/a * max 0 (R-a) := by
  intro R a M
  let L := chartLength (n:=n) (d:=d) w.val
  let f := fun r : ℝ => (decode n d w.val).eval (r/(r+L))/r
  have ha : 0 < a := mul_pos (knot_geometry w).1 (isStepProfile w).edge_pos
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hM : 0 ≤ M := (abs_nonneg _).trans (scaledSlope_le_max w 0)
  have zero {b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) : (∫ r in (0 : ℝ)..b, f r) = 0 := by
    refine Eq.trans ?_ (intervalIntegral.integral_zero (a:=0) (b:=b) (E:=ℝ) (μ:=volume))
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hb] at hr
    simp [f,zero_inside w hr.1 (hr.2.trans hba),L]
  change |∫ r in (0 : ℝ)..R, f r| ≤ _
  by_cases small : R ≤ a
  · rw [zero hR small,max_eq_left (sub_nonpos.mpr small),mul_zero,abs_zero]
  · have ar := le_of_not_ge small
    have eq : (∫ r in (0 : ℝ)..R, f r) = ∫ r in a..R, f r := by
      rw [intervalIntegral.integral_of_le hR,intervalIntegral.integral_of_le ar]
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s:=Ioc a R) (t:=Ioc 0 R) measurableSet_Ioc
        (fun _ h => ⟨ha.trans h.1,h.2⟩)
      intro r hr
      have le : r ≤ a := le_of_not_gt (fun h => hr.2 ⟨h,hr.1.2⟩)
      simp [f,L,zero_inside w hr.1.1.le le]
    rw [eq,max_eq_right (sub_nonneg.mpr ar)]
    have bnd := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=R) (C:=M/a) (f:=f) (by
      intro r hr
      rw [Set.uIoc_of_le ar] at hr
      have pos := ha.trans hr.1
      have val := scaledSlope_le_max w (r^2)
      let o : Coord [] := fun i => Fin.elim0 i
      rw [← evaluate_scaledDerivative w _ o,evaluate_stepValue,Real.sqrt_sq pos.le] at val
      change |(decode n d w.val).eval (r/(r+L))| ≤ M at val
      simpa only [Real.norm_eq_abs,f,abs_div,abs_of_pos pos] using
        (div_le_div₀ hM val ha hr.1.le))
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ar)] using bnd

end
end AlpogeBuckmaster.Translation.StepPhase
