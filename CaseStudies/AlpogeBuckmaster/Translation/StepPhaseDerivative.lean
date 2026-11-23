import Translation.StepSlope
import Translation.StepPhaseValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation MeasureTheory Set Filter
open scoped Topology
noncomputable section

private theorem continuous_step (w : (certificate n d).witness) :
    ContinuousOn (decode n d w.val).eval (Icc 0 1) := by
  let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
  obtain ⟨_,h0,h1,mono⟩ := knot_geometry w
  change k 0 = 0 at h0
  change k (Fin.last _) = 1 at h1
  change StrictMono k at mono
  have contiguous (j : Fin (n+3)) : ContinuousOn (decode n d w.val).eval (Icc (k 0) (k j)) := by
    induction j using Fin.induction with
    | zero => simp
    | succ i ih =>
      rw [← Icc_union_Icc_eq_Icc (mono.monotone (Fin.zero_le i.castSucc)) (mono.monotone i.castSucc_le_succ)]
      apply ih.union_of_isClosed _ isClosed_Icc isClosed_Icc
      apply ((decode n d w.val).piece i.val).continuous.continuousOn.congr
      intro t ht
      exact closed_cell w i t ht.1 ht.2
  simpa only [h0,h1] using contiguous (Fin.last (n+2))

private theorem radial_continuous (w : (certificate n d).witness) :
    let L := chartLength (n:=n) (d:=d) w.val
    ContinuousOn (fun r : ℝ => (decode n d w.val).eval (r/(r+L))/r) (Ici 0) := by
  intro L
  let S := decode n d w.val
  let t := fun r : ℝ => r/(r+L)
  have hL : 0 < L := (knot_geometry w).1
  have ct : ContinuousOn t (Ici 0) := continuous_id.continuousOn.div
    (continuous_id.add continuous_const).continuousOn (fun r hr => (add_pos_of_nonneg_of_pos hr hL).ne')
  have maps : MapsTo t (Ici 0) (Icc 0 1) := by
    intro r hr
    have hden := add_pos_of_nonneg_of_pos hr hL
    exact ⟨div_nonneg hr hden.le,((div_lt_one hden).2 (by linarith)).le⟩
  intro r hr
  change 0 ≤ r at hr
  rcases eq_or_lt_of_le hr with he|hp
  · subst r
    apply (continuousWithinAt_const (b := (0 : ℝ))).congr_of_eventuallyEq_of_mem _ (Set.mem_Ici.mpr le_rfl)
    have h0 : t 0 = 0 := zero_div _
    have edgePos := (isStepProfile w).edge_pos
    have small := (ct 0 (Set.mem_Ici.mpr (le_refl 0))).eventually_lt_const (h0 ▸ edgePos)
    filter_upwards [small,self_mem_nhdsWithin] with r hsmall hr
    have hl : knotTable n d w.val (vecCoord (0 : Fin (n+2)).castSucc) ≤ t r :=
      (knot_geometry w).2.1.le.trans (maps hr).1
    have h := closed_cell w 0 (t r) hl hsmall.le
    change S.eval (t r)/r = 0
    rw [show S.eval (t r) = 0 by simpa only [Fin.val_zero,(end_pieces w).1,Polynomial.eval_zero] using h,zero_div]
  · exact ((continuous_step w).comp ct maps r hr).div continuousWithinAt_id hp.ne'

/-- On positive squared radii the phase is differentiable by the fundamental
theorem of calculus and the square-root chain rule. -/
theorem stepPhase_hasDerivAt (w : (certificate n d).witness) {s : ℝ} (hs : 0 < s) :
    let L := chartLength (n:=n) (d:=d) w.val
    let S := decode n d w.val
    let R := Real.sqrt s
    HasDerivAt (stepPhase L S) (S.eval (R/(R+L))/R*(1/(2*R))) s := by
  intro L S R
  let f := fun r : ℝ => S.eval (r/(r+L))/r
  have hR : 0 < R := Real.sqrt_pos.mpr hs
  have hc : ContinuousOn f (Ici 0) := radial_continuous w
  have hi : IntervalIntegrable f volume 0 R := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hR.le]
    exact hc.mono Icc_subset_Ici_self
  have hm := (hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter (μ:=volume) isOpen_Ioi R hR
  exact (intervalIntegral.integral_hasDerivAt_right hi hm
    ((hc R hR.le).continuousAt (Ici_mem_nhds hR))).comp s (Real.hasDerivAt_sqrt hs.ne')

/-- The scaled-slope output is the derivative of the authors' phase,
multiplied by twice the squared radius. This includes the origin. -/
theorem evaluate_scaledDerivative (w : (certificate n d).witness) (s : ℝ) (o : Coord []) :
    ((evaluate n d).eval (.cons w.val (.cons (fun _ => s) .nil))).get (.next .here) o =
      2*s*deriv (stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val)) s := by
  let L := chartLength (n:=n) (d:=d) w.val
  let S := decode n d w.val
  refine (evaluate_stepValue w s o).trans ?_
  change S.eval (Real.sqrt s/(Real.sqrt s+L)) = 2*s*deriv (stepPhase L S) s
  by_cases hs : 0 < s
  · let R := Real.sqrt s
    rw [(stepPhase_hasDerivAt w hs).deriv]
    change S.eval (R/(R+L)) = 2*s*(S.eval (R/(R+L))/R*(1/(2*R)))
    have hR : 0 < R := Real.sqrt_pos.mpr hs
    have sq : R^2=s := Real.sq_sqrt hs.le
    rw [← sq]
    field_simp
  · have h0 : S.eval 0 = 0 := by
      have e := closed_cell w 0 0 (knot_geometry w).2.1.le (isStepProfile w).edge_pos.le
      simpa only [Fin.val_zero,(end_pieces w).1,Polynomial.eval_zero] using e
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hs),zero_div,h0]
    rcases (le_of_not_gt hs).eq_or_lt with rfl|hn
    · ring
    · have vanish : stepPhase L S =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [gt_mem_nhds hn] with x hx
        simp [stepPhase,Real.sqrt_eq_zero_of_nonpos hx.le]
      rw [vanish.deriv_eq,deriv_const,mul_zero]

end
end AlpogeBuckmaster.Translation.StepPhase
