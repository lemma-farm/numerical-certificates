import Translation.StepIntegralBound
import Certificate.StepIntegralBound
import Auxiliary.ProfilePhase

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
noncomputable section

private theorem scale_eval (w : Tensor (Data n d)) (s : ℝ) (o : Coord []) :
    ((integralScale n d).eval (.cons w (.cons (fun _ => s) .nil))).get .here o =
      max 0 (Real.sqrt s-zeroRadius n d w)/zeroRadius n d w := by
  let L := chartLength (n:=n) (d:=d) w
  let k := knotTable n d w
  let gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)
  let e := ∑ u : Coord [n+3], gate (u 0).val 1 * k u
  have edgeRead : e = edge n d w := by
    unfold e
    rw [sumVector]
    let j := (0 : Fin (n+2)).succ
    change (∑ i : Fin (n+3), gate i.val j.val * k (vecCoord i)) = k (vecCoord j)
    have select (i : Fin (n+3)) : gate i.val j.val = if i=j then 1 else 0 := by
      by_cases h : i=j <;> simp [gate,sub_eq_zero,h,Fin.ext_iff.symm]
    simp [select,ite_mul]
  let a := ∑ _ : Coord [], ∑ _ : Coord [], L*e
  change (∑ _ : Coord [], ∑ _ : Coord [], ((Real.sqrt s-a)+Real.sqrt ((Real.sqrt s-a)^2))/(2*a)) = _
  have ha : a=zeroRadius n d w := by simp [a,edgeRead,zeroRadius,L,Coord]
  simp only [ha,Real.sqrt_sq_eq_abs]
  have scalarSum (z : ℝ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp only [scalarSum]
  rcases le_total 0 (Real.sqrt s-zeroRadius n d w) with h|h
  · rw [abs_of_nonneg h,max_eq_right h]; ring
  · rw [abs_of_nonpos h,max_eq_left h]; ring

private theorem budget_entry (w : Tensor (Data n d)) (s : ℝ) (j : Fin (n+2)) :
    ((integralBounds n d).eval (.cons w (.cons (fun _ => s) .nil))).get .here (vecCoord j) =
      ((slopeBounds n d).eval (.cons w .nil)).get .here (vecCoord j) *
        (max 0 (Real.sqrt s-zeroRadius n d w)/zeroRadius n d w) := by
  unfold integralBounds
  rw [TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval,TensorMap.pipeMaps_eval]
  let v := ((slopeBounds n d).eval (.cons w .nil)).get .here
  let q := ((integralScale n d).eval (.cons w (.cons (fun _ => s) .nil))).get .here
  let gate (a b : Fin (n+2)) : ℝ := ((if (a.val : ℤ)-b.val=0 then 1 else 0 : ℤ) : ℝ)
  change (∑ u : Coord [n+2], ∑ z : Coord [], v u*q z*gate j (u 0)) = _
  rw [sumVector]
  change (∑ i : Fin (n+2), ∑ z : Coord [], v (vecCoord i)*q z*gate j i) = _
  have sel (i : Fin (n+2)) : gate j i = if j=i then 1 else 0 := by
    by_cases h : j=i <;> simp [gate,sub_eq_zero,h,Fin.ext_iff.symm]
  have hq (z : Coord []) : q z = max 0 (Real.sqrt s-zeroRadius n d w)/zeroRadius n d w :=
    scale_eval w s z
  simp [hq,sel,Coord,mul_ite,v]

/-- A finite family of inequalities at one query bound certifies every smaller
squared-radius query. In particular the cap need never be supplied as an oracle. -/
theorem integral_le_of_budget (w : (certificate n d).witness) {upper B : ℝ}
    (budget : ∀ j : Fin (n+2), ((integralBounds n d).eval
      (.cons w.val (.cons (fun _ => upper) .nil))).get .here (vecCoord j) ≤ B)
    (s : ℝ) (hs : s ≤ upper) :
    |stepPhase (chartLength (n:=n) (d:=d) w.val) (decode n d w.val) s| ≤ B := by
  let v (j : Fin (n+2)) := ((slopeBounds n d).eval (.cons w.val .nil)).get .here (vecCoord j)
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup' (s:=Finset.univ) Finset.univ_nonempty v
  have proof := integral_enclosed w s
  change _ ≤ Finset.univ.sup' Finset.univ_nonempty v / _ * _ at proof
  rw [hj] at proof
  have nonneg : 0 ≤ v j := hj ▸ (abs_nonneg _).trans (scaledSlope_le_max w 0)
  have a : 0 < zeroRadius n d w.val := mul_pos (knot_geometry w).1 (isStepProfile w).edge_pos
  refine proof.trans ((mul_le_mul_of_nonneg_left (max_le_max_left 0
    (sub_le_sub_right (Real.sqrt_le_sqrt hs) _)) (div_nonneg nonneg a.le)).trans ?_)
  have h := budget j
  rw [budget_entry] at h
  convert h using 1; ring

end
end AlpogeBuckmaster.Translation.StepPhase

namespace AlpogeBuckmaster.Translation.ProfileField
open NumericalCertificates RealNode Breakdown.CellReduction.Instantiation
noncomputable section

/-- The finite bounds at the upper squared radius and the paper integral at the
query radius use the very same coefficients in the field witness. -/
theorem integral_le_of_budget (c : Chart) (rs : List Member) (w : (certificate c rs).witness)
    {upper B : ℝ} (budget : ∀ j : Fin (c.stepCells+2),
      ((integralBounds c rs).eval (.cons w.val (.cons (fun _ => upper) .nil))).get .here (vecCoord j) ≤ B)
    (s : ℝ) (hs : s ≤ upper) :
    let v := stepData c rs w.val
    |stepPhase (StepPhase.chartLength (n:=c.stepCells) (d:=c.stepDegree) v)
      (StepPhase.decode c.stepCells c.stepDegree v) s| ≤ B := by
  apply StepPhase.integral_le_of_budget (stepWitness c rs w) _ s hs
  intro j
  have h := budget j
  rw [integralBounds,TensorMap.pipeMaps_eval] at h
  exact h

end
end AlpogeBuckmaster.Translation.ProfileField
