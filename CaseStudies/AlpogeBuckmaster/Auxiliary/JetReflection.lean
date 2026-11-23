import NumericalCertificates.Auxiliary
import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode
noncomputable section

def reflectionCoord (r : Fin m) (i : Fin n) (p : Fin d) : Coord [m,n,d] :=
  Fin.cases r (Fin.cases i (Fin.cases p (fun j => Fin.elim0 j)))

private def indicator (i j : ℤ) : ℝ := ((if i-j=0 then 1 else 0 : ℤ) : ℝ)

private theorem indicator_fin (i j : Fin n) :
    indicator i.val j.val = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [indicator,sub_eq_zero,h,Fin.ext_iff.symm]

private theorem residual_at (v : Coord [m,n,d] → ℂ) (r : Fin m) (i : Fin n) (p : Fin d) (ε : ℝ) :
    (∑ u : Coord [m,n,d], ∑ _ : Coord [],
      (ε-Real.sqrt ((v u).re^2+(v u).im^2))*indicator r.val (u 0).val*
        indicator i.val (u 1).val*indicator p.val (u 2).val) =
      ε-‖v (reflectionCoord r i p)‖ := by
  let t := reflectionCoord r i p
  rw [Finset.sum_eq_single t]
  · change (∑ _ : Coord [], (ε-Real.sqrt ((v t).re^2+(v t).im^2)) *
      indicator r.val r.val*indicator i.val i.val*indicator p.val p.val) = _
    simp [indicator_fin, Coord, t, Complex.norm_def, Complex.normSq_apply, pow_two]
  · intro u _ hu
    have miss : r ≠ u 0 ∨ i ≠ u 1 ∨ p ≠ u 2 := by
      by_contra! h
      apply hu
      funext j
      refine Fin.cases h.1.symm (fun k => ?_) j
      refine Fin.cases h.2.1.symm (fun l => ?_) k
      exact Fin.cases h.2.2.symm (fun e => Fin.elim0 e) l
    rcases miss with h | h | h <;>
      simp only [indicator_fin r (u 0), indicator_fin i (u 1), indicator_fin p (u 2)] <;> simp [h]
  · simp

private def transform (odd conj : Bool) (p : ℤ) (z : ℂ) : ℂ :=
  let sign : ℂ := 2*(indicator (p%2) 0 : ℂ)-1
  (if odd then -sign else sign) * (if conj then ⟨z.re,-z.im⟩ else z)

private theorem transform_nat (odd conj : Bool) (p : ℕ) (z : ℂ) :
    transform odd conj p z = (if odd then -1 else 1) * (-1 : ℂ)^p *
      (if conj then starRingEnd ℂ z else z) := by
  have parity : (2*(indicator ((p : ℤ)%2) 0 : ℂ)-1) = (-1 : ℂ)^p := by
    rcases Nat.even_or_odd p with h | h
    · obtain ⟨k,hk⟩ := h
      rw [hk, ← two_mul]
      norm_num [indicator, pow_mul]
    · obtain ⟨k,hk⟩ := h
      rw [hk]
      simp [indicator, pow_add, pow_mul]
  unfold transform
  rw [parity]
  cases odd <;> cases conj <;> simp <;> rfl

private theorem difference_at (c : Coord [m,n] → ℂ) (r : Fin m) (s f : Fin n) (T : ℂ → ℂ) :
    (∑ v : Coord [m,n],
      ((indicator (v 1).val f.val : ℂ)*c v - (indicator (v 1).val s.val : ℂ)*T (c v)) *
        (indicator r.val (v 0).val : ℂ)) =
      c (pairCoord r f) - T (c (pairCoord r s)) := by
  rw [sumMatrix]
  change (∑ a : Fin m, ∑ b : Fin n,
    ((indicator b.val f.val : ℂ)*c (pairCoord a b) - (indicator b.val s.val : ℂ)*T (c (pairCoord a b))) *
      (indicator r.val a.val : ℂ)) = _
  have gate {k} (a b : Fin k) : (indicator a.val b.val : ℂ) = if a=b then 1 else 0 := by
    rw [indicator_fin]; split <;> simp
  simp [gate, mul_ite, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_irrel]

/-- The node residual compares the reversed column with the signed, optionally
conjugated value stored in the original column. -/
theorem node_reflection_margin (t x : Axis) (odd conj : Bool) (w : Tensor (Data t x))
    (ε : ℝ) (r : Fin t.width) (i : Fin (x.cells+1)) (p : Fin x.depth) (s f : Fin x.width)
    (hs : s.val = i.val*x.depth+p.val) (hf : f.val = i.rev.val*x.depth+p.val) :
    let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    ((reflection t x odd conj).eval (.cons w (.cons (fun _ => ε) .nil))).get (.next .here)
      (reflectionCoord r i p) = ε-‖c (pairCoord r f) -
        (if odd then -1 else 1)*(-1 : ℂ)^p.val*
          (if conj then starRingEnd ℂ (c (pairCoord r s)) else c (pairCoord r s))‖ := by
  intro c
  let D (o : Coord [t.width,x.cells+1,x.depth]) := ∑ v : Coord [t.width,x.width],
    ((indicator (v 1).val (((x.cells : ℤ)-(o 1).val)*x.depth+(o 2).val) : ℂ)*c v -
      (indicator (v 1).val (((o 1).val : ℤ)*x.depth+(o 2).val) : ℂ)*
        transform odd conj (o 2).val (c v))*(indicator (o 0).val (v 0).val : ℂ)
  have margin : ((reflection t x odd conj).eval (.cons w (.cons (fun _ => ε) .nil))).get
      (.next .here) (reflectionCoord r i p) = ε - ‖D (reflectionCoord r i p)‖ := by
    cases odd <;> cases conj <;> exact residual_at D r i p ε
  have rev : (x.cells : ℤ)-i.val = (i.rev.val : ℤ) := by rw [Fin.val_rev]; omega
  have src : ((i.val : ℤ)*x.depth+p.val) = (s.val : ℤ) := by rw [hs]; push_cast; rfl
  have dst : (((x.cells : ℤ)-i.val)*x.depth+p.val) = (f.val : ℤ) := by rw [rev,hf]; push_cast; rfl
  have diff : D (reflectionCoord r i p) = c (pairCoord r f) - transform odd conj p.val (c (pairCoord r s)) := by
    change (∑ v : Coord [t.width,x.width],
      ((indicator (v 1).val (((x.cells : ℤ)-i.val)*x.depth+p.val) : ℂ)*c v -
       (indicator (v 1).val ((i.val : ℤ)*x.depth+p.val) : ℂ)*
         transform odd conj p.val (c v)) * (indicator r.val (v 0).val : ℂ)) = _
    rw [src,dst,difference_at]
  rw [margin,diff,transform_nat]

/-- The bubble residual compares the reversed column with the signed, optionally
conjugated value stored in the original column. -/
theorem bubble_reflection_margin (t x : Axis) (odd conj : Bool) (w : Tensor (Data t x))
    (ε : ℝ) (r : Fin t.width) (i : Fin (x.cells)) (p : Fin x.bubbles) (s f : Fin x.width)
    (hs : s.val = x.nodes+i.val*x.bubbles+p.val) (hf : f.val = x.nodes+i.rev.val*x.bubbles+p.val) :
    let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    ((reflection t x odd conj).eval (.cons w (.cons (fun _ => ε) .nil))).get (.next (.next .here))
      (reflectionCoord r i p) = ε-‖c (pairCoord r f) -
        (if odd then -1 else 1)*(-1 : ℂ)^p.val*
          (if conj then starRingEnd ℂ (c (pairCoord r s)) else c (pairCoord r s))‖ := by
  intro c
  let D (o : Coord [t.width,x.cells,x.bubbles]) := ∑ v : Coord [t.width,x.width],
    ((indicator (v 1).val ((x.nodes : ℤ)+(((x.cells : ℤ)-1)-(o 1).val)*x.bubbles+(o 2).val) : ℂ)*c v -
      (indicator (v 1).val ((x.nodes : ℤ)+((o 1).val : ℤ)*x.bubbles+(o 2).val) : ℂ)*
        transform odd conj (o 2).val (c v))*(indicator (o 0).val (v 0).val : ℂ)
  have margin : ((reflection t x odd conj).eval (.cons w (.cons (fun _ => ε) .nil))).get
      (.next (.next .here)) (reflectionCoord r i p) = ε - ‖D (reflectionCoord r i p)‖ := by
    cases odd <;> cases conj <;> exact residual_at D r i p ε
  have rev : ((x.cells : ℤ)-1)-i.val = (i.rev.val : ℤ) := by rw [Fin.val_rev]; omega
  have src : ((x.nodes : ℤ)+(i.val : ℤ)*x.bubbles+p.val) = (s.val : ℤ) := by rw [hs]; push_cast; rfl
  have dst : ((x.nodes : ℤ)+(((x.cells : ℤ)-1)-i.val)*x.bubbles+p.val) = (f.val : ℤ) := by rw [rev,hf]; push_cast; rfl
  have diff : D (reflectionCoord r i p) = c (pairCoord r f) - transform odd conj p.val (c (pairCoord r s)) := by
    change (∑ v : Coord [t.width,x.width],
      ((indicator (v 1).val ((x.nodes : ℤ)+(((x.cells : ℤ)-1)-i.val)*x.bubbles+p.val) : ℂ)*c v -
       (indicator (v 1).val ((x.nodes : ℤ)+(i.val : ℤ)*x.bubbles+p.val) : ℂ)*
         transform odd conj p.val (c v)) * (indicator r.val (v 0).val : ℂ)) = _
    rw [src,dst,difference_at]
  rw [margin,diff,transform_nat]

end
end AlpogeBuckmaster.Translation.JetSpline
