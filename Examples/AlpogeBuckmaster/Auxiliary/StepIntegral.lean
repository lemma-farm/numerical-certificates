import Auxiliary.StepPrimitive

namespace AlpogeBuckmaster.Translation.StepPhase
open NumericalCertificates RealNode MeasureTheory
noncomputable section

private def scalar (z : ℝ) : Tensor R0 := fun _ => z
private def origin : Coord [] := fun i => Fin.elim0 i

private def lengthTensor (w : Tensor (Data n d)) : Tensor R0 :=
  (lengthSlot (n:=n) (d:=d) (.here : Slot [Data n d] _)).eval (.cons w .nil)

def chartLength (w : Tensor (Data n d)) := lengthTensor (n:=n) (d:=d) w origin

def knotTable (n d : ℕ) (w : Tensor (Data n d)) : Tensor (Vec (n+3)) :=
  (knotsSlot (n:=n) (d:=d) (.here : Slot [Data n d] _)).eval (.cons w .nil)

def coefficients (n d : ℕ) (w : Tensor (Data n d)) : Tensor (Mat (n+2) (d+1)) :=
  (coeffSlot (n:=n) (d:=d) (.here : Slot [Data n d] _)).eval (.cons w .nil)

private def gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (a b : Fin k) : gate a.val b.val = if a=b then 1 else 0 := by
  by_cases e : a=b <;> simp [gate,sub_eq_zero,e,Fin.ext_iff.symm]

private theorem pick (f : Coord [k] → ℝ) (i : Fin k) :
    (∑ u : Coord [k], gate (u 0).val i.val * f u) = f (vecCoord i) := by
  rw [sumVector]
  change (∑ j : Fin k, gate j.val i.val * f (vecCoord j)) = _
  simp [gate_fin,ite_mul]

theorem knot_geometry (w : (certificate n d).witness) :
    let k := fun i : Fin (n+3) => knotTable n d w.val (vecCoord i)
    0 < chartLength (n:=n) (d:=d) w.val ∧ k 0 = 0 ∧ k (Fin.last (n+2)) = 1 ∧ StrictMono k := by
  intro k
  let v := knotTable n d w.val
  have pass (ε : ℝ) (he : 0 < ε) :
      (certificate n d).conclusion.Mem w.val (.cons (scalar ε) .nil) :=
    w.property _ ⟨fun _ => he,trivial⟩
  have endpoints (ε : ℝ) (he : 0 < ε) : 0 < ε - |k 0| ∧ 0 < ε - |k (Fin.last (n+2))-1| := by
    have first := (pass ε he).2.2.1 origin
    have last := (pass ε he).2.2.2.1 origin
    change 0 < ∑ u : Coord [n+3], ∑ _ : Coord [], gate (u 0).val 0*(ε-Real.sqrt ((v u)^2)) at first
    change 0 < ∑ u : Coord [n+3], ∑ _ : Coord [], gate (u 0).val (n+2 : ℕ)*(ε-Real.sqrt ((v u-1)^2)) at last
    simp only [Real.sqrt_sq_eq_abs] at first last
    have sums (i : Fin (n+3)) (f : Coord [n+3] → ℝ) :
        (∑ u : Coord [n+3], ∑ _ : Coord [], gate (u 0).val i.val*f u) = f (vecCoord i) := by
      simpa [Coord] using pick f i
    exact ⟨first.trans_eq (sums 0 (fun u => ε-|v u|)),
      last.trans_eq (sums (Fin.last (n+2)) (fun u => ε-|v u-1|))⟩
  have zero (a : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 < ε - |a|) : a=0 := by
    by_contra hn
    simpa using h _ (abs_pos.mpr hn)
  refine ⟨(pass 1 zero_lt_one).1 origin,zero _ (fun ε he => (endpoints ε he).1),
    sub_eq_zero.mp (zero _ (fun ε he => (endpoints ε he).2)),Fin.strictMono_iff_lt_succ.mpr ?_⟩
  intro i
  have gap := (pass 1 zero_lt_one).2.1 (vecCoord i)
  change 0 < ∑ u : Coord [n+3], (gate (u 0).val ((i.val : ℤ)+1)-gate (u 0).val i.val)*v u at gap
  have hs : (i.val : ℤ)+1 = (i.succ.val : ℤ) := by change _ = ((i.val+1 : ℕ) : ℤ); omega
  rw [hs] at gap
  change 0 < ∑ u : Coord [n+3], (gate (u 0).val i.succ.val-gate (u 0).val i.castSucc.val)*v u at gap
  simp only [sub_mul,Finset.sum_sub_distrib,pick] at gap
  exact sub_pos.mp gap

def lowerKnot (n d : ℕ) (w : Tensor (Data n d)) (i : Fin (n+1)) :=
  knotTable n d w (vecCoord i.succ.castSucc)

def upperKnot (n d : ℕ) (w : Tensor (Data n d)) (i : Fin (n+1)) :=
  knotTable n d w (vecCoord i.succ.succ)

def clipped (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) (i : Fin (n+1)) :=
  max (lowerKnot n d w i) (min (upperKnot n d w i) (Real.sqrt s/(Real.sqrt s+chartLength (n:=n) (d:=d) w)))

private theorem endpoint_eval (v : Slot Γ (Vec (n+3))) (env : Tuple Tensor Γ) (offset : ℕ)
    (u : Coord [n+1]) (j : Fin (n+3)) (hj : (u 0).val + offset = j.val) :
    (endpointSlots offset v).eval env u = env.get v (vecCoord j) := by
  change (∑ z : Coord [n+3], gate (z 0).val ((u 0).val+(offset:ℤ))*env.get v z) = _
  rw [← Nat.cast_add,hj]
  exact pick _ _

private def mx (a b : ℝ) := (a+b+Real.sqrt ((a-b)^2))/2
private def mn (a b : ℝ) := (a+b-Real.sqrt ((a-b)^2))/2

private theorem mx_eq (a b : ℝ) : mx a b = max a b := by
  unfold mx
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a b with h|h
  · rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem mn_eq (a b : ℝ) : mn a b = min a b := by
  unfold mn
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a b with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; ring

private theorem clip_eval (a b : Slot Γ (Vec m)) (t : Slot Γ R0) (env : Tuple Tensor Γ)
    (r : ℝ) (ht : env.get t = scalar r) (o : Coord [m]) :
    (clippedEndpoint a b t).eval env o =
      max (env.get a (vecCoord (o 0))) (min (env.get b (vecCoord (o 0))) r) := by
  change (∑ u : Coord [m], ∑ v : Coord [m], ∑ z : Coord [],
    mx (env.get a u) (mn (env.get b v) (env.get t z))*gate (o 0).val (u 0).val*gate (o 0).val (v 0).val) = _
  rw [ht]
  simp_rw [sumVector]
  let idx : Fin m := o 0
  change (∑ i : Fin m, ∑ j : Fin m, ∑ _ : Coord [],
    mx (env.get a (vecCoord i)) (mn (env.get b (vecCoord j)) r)*gate idx.val i.val*gate idx.val j.val) = _
  simp_rw [gate_fin]
  simp [Coord,mul_ite,mx_eq,mn_eq]
  rfl

private def ends (n d : ℕ) (w : Tensor (Data n d)) (offset : ℕ) : Tensor (Vec (n+1)) :=
  (endpointSlots (n:=n) offset (.here : Slot [Vec (n+3)] _)).eval (.cons (knotTable n d w) .nil)

private def radiusTensor (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) : Tensor R0 :=
  (normalizedRadius (.here : Slot [R0,R0] _) (.next .here)).eval
    (.cons (scalar s) (.cons (lengthTensor (n:=n) (d:=d) w) .nil))

private def clipTensor (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) : Tensor (Vec (n+1)) :=
  (clippedEndpoint (.here : Slot [Vec (n+1),Vec (n+1),R0] _) (.next .here) (.next (.next .here))).eval
    (.cons (ends n d w 1) (.cons (ends n d w 2) (.cons (radiusTensor n d w s) .nil)))

private theorem tables_eval (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) :
    (tables n d).eval (.cons w (.cons (scalar s) .nil)) =
      .cons (coefficients n d w) (.cons (knotTable n d w) (.cons (scalar s) (.cons (lengthTensor (n:=n) (d:=d) w) .nil))) := rfl

private theorem intervals_eval (n d : ℕ) (c : Tensor (Mat (n+2) (d+1))) (k : Tensor (Vec (n+3)))
    (s L : Tensor R0) :
    (intervals n d).eval (.cons c (.cons k (.cons s (.cons L .nil)))) =
      .cons c (.cons ((endpointSlots 1 (.here : Slot [Vec (n+3)] _)).eval (.cons k .nil))
        (.cons ((endpointSlots 2 (.here : Slot [Vec (n+3)] _)).eval (.cons k .nil))
          (.cons ((normalizedRadius (.here : Slot [R0,R0] _) (.next .here)).eval (.cons s (.cons L .nil))) .nil))) := rfl

private theorem clip_raw (n d : ℕ) (c : Tensor (Mat (n+2) (d+1))) (l u : Tensor (Vec (n+1))) (r : Tensor R0) :
    (clip n d).eval (.cons c (.cons l (.cons u (.cons r .nil)))) =
      .cons c (.cons l (.cons ((clippedEndpoint (.here : Slot [Vec (n+1),Vec (n+1),R0] _) (.next .here) (.next (.next .here))).eval
        (.cons l (.cons u (.cons r .nil)))) .nil)) := rfl

private theorem integralInputs_raw (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) :
    (integralInputs n d).eval (.cons w (.cons (scalar s) .nil)) =
      .cons (coefficients n d w) (.cons (ends n d w 1) (.cons (clipTensor n d w s) .nil)) := by
  rw [integralInputs,TensorMap.pipeMaps_eval,tables_eval,TensorMap.pipeMaps_eval,intervals_eval,clip_raw]
  rfl

private theorem lower_eval (n d : ℕ) (w : Tensor (Data n d)) (j : Coord [n+1]) :
    ends n d w 1 j = lowerKnot n d w (j 0) :=
  endpoint_eval (.here : Slot [Vec (n+3)] _) (.cons (knotTable n d w) .nil) 1 j (j 0).succ.castSucc rfl

private theorem upper_eval (n d : ℕ) (w : Tensor (Data n d)) (j : Coord [n+1]) :
    ends n d w 2 j = upperKnot n d w (j 0) :=
  endpoint_eval (.here : Slot [Vec (n+3)] _) (.cons (knotTable n d w) .nil) 2 j (j 0).succ.succ rfl

private theorem radius_eval (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) :
    radiusTensor n d w s = scalar (Real.sqrt s/(Real.sqrt s+chartLength (n:=n) (d:=d) w)) := by
  funext j
  let L := lengthTensor (n:=n) (d:=d) w
  have hL (v : Coord []) : L v = chartLength (n:=n) (d:=d) w :=
    congrArg L (by funext t; exact Fin.elim0 t)
  change (∑ _ : Coord [], ∑ v : Coord [], Real.sqrt s / (Real.sqrt s + L v)) = _
  simp [Coord,hL,scalar]

private theorem clipTensor_eval (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) (j : Coord [n+1]) :
    clipTensor n d w s j = clipped n d w s (j 0) := by
  let env : Tuple Tensor [Vec (n+1),Vec (n+1),R0] :=
    .cons (ends n d w 1) (.cons (ends n d w 2) (.cons (radiusTensor n d w s) .nil))
  change (clippedEndpoint (.here : Slot [Vec (n+1),Vec (n+1),R0] _) (.next .here) (.next (.next .here))).eval env j = _
  rw [clip_eval (.here : Slot [Vec (n+1),Vec (n+1),R0] _) (.next .here) (.next (.next .here)) env _ (radius_eval n d w s)]
  exact congrArg₂ max (lower_eval n d w _) (congrArg₂ min (upper_eval n d w _) rfl)

private theorem integralInputs_eval (n d : ℕ) (w : Tensor (Data n d)) (s : ℝ) :
    (integralInputs n d).eval (.cons w (.cons (scalar s) .nil)) =
      .cons (coefficients n d w) (.cons (fun u => lowerKnot n d w (u 0))
        (.cons (fun u => clipped n d w s (u 0)) .nil)) := by
  rw [integralInputs_raw, funext (lower_eval n d w), funext (clipTensor_eval n d w s)]

/-- For every squared radius, the first output of the phase evaluator is a
sum of ordinary integrals of its physical-radius cell polynomials. All
endpoint and chart hypotheses are consequences of the step witness. -/
theorem evaluate_integral (w : (certificate n d).witness) (s : ℝ) (o : Coord []) :
    ((evaluate n d).eval (.cons w.val (.cons (scalar s) .nil))).get .here o =
      ∑ i : Fin (n+1), ∫ r in chartRadius (chartLength (n:=n) (d:=d) w.val) (lowerKnot n d w.val i)..
          chartRadius (chartLength (n:=n) (d:=d) w.val) (clipped n d w.val s i),
        (∑ p : Fin (d+1), coefficients n d w.val (pairCoord i.succ p) *
          (r/(r+chartLength (n:=n) (d:=d) w.val))^p.val)/r := by
  obtain ⟨hL,h0,h1,mono⟩ := knot_geometry w
  rw [evaluate,TensorMap.pipeMaps_eval,integralInputs_eval]
  let env : Tuple Tensor (IntegralInputs n d) := .cons (coefficients n d w.val)
    (.cons (fun u => lowerKnot n d w.val (u 0)) (.cons (fun u => clipped n d w.val s (u 0)) .nil))
  apply valueStep_integral (.here : Slot (IntegralInputs n d) _) (.next .here) (.next (.next .here)) env o hL
  intro i
  have left : (0 : Fin (n+3)) < i.succ.castSucc := by change 0 < i.val+1; omega
  have right : i.succ.castSucc < Fin.last (n+2) := Fin.castSucc_lt_last _
  have hl : 0 < lowerKnot n d w.val i := h0 ▸ mono left
  have hu : lowerKnot n d w.val i < 1 := h1 ▸ mono right
  have hr : Real.sqrt s/(Real.sqrt s+chartLength (n:=n) (d:=d) w.val) < 1 :=
    (div_lt_one (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hL)).2 (by linarith)
  exact ⟨hl,le_max_left _ _,max_lt hu ((min_le_right _ _).trans_lt hr)⟩

/-- The second evaluator output sums polynomial increments over the same
clipped cells and coefficient rows as the first output. -/
theorem evaluate_increments (w : Tensor (Data n d)) (s : ℝ) (o : Coord []) :
    ((evaluate n d).eval (.cons w (.cons (scalar s) .nil))).get (.next .here) o =
      ∑ i : Fin (n+1), ∑ p : Fin (d+1), coefficients n d w (pairCoord i.succ p) *
        ((clipped n d w s i)^p.val-(lowerKnot n d w i)^p.val) := by
  rw [evaluate,TensorMap.pipeMaps_eval,integralInputs_eval]
  change (∑ u : Coord [n+2,d+1], ∑ a : Coord [n+1], ∑ b : Coord [n+1],
    gate (u 0).val (((a 0).val : ℤ)+1)*coefficients n d w u *
      ((clipped n d w s (b 0))^((u 1).val : ℤ).toNat - (lowerKnot n d w (a 0))^((u 1).val : ℤ).toNat) *
      gate (a 0).val (b 0).val) = _
  simp_rw [sumMatrix,sumVector]
  change (∑ h : Fin (n+2), ∑ p : Fin (d+1), ∑ i : Fin (n+1), ∑ j : Fin (n+1),
    gate h.val ((i.val : ℤ)+1)*coefficients n d w (pairCoord h p) *
      ((clipped n d w s j)^p.val - (lowerKnot n d w i)^p.val) * gate i.val j.val) = _
  have succ (i : Fin (n+1)) : (i.val : ℤ)+1 = (i.succ.val : ℤ) := by
    change _ = ((i.val+1 : ℕ) : ℤ); omega
  simp_rw [succ,gate_fin]
  rw [Fin.sum_univ_succ]
  have hz (j : Fin (n+1)) : (0 : Fin (n+2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp [ite_mul,mul_ite,hz]

end
end AlpogeBuckmaster.Translation.StepPhase
