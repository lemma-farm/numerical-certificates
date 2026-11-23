import NumericalCertificates.Auxiliary
import Certificate.JetSpline

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode
noncomputable section

/-- The cell-by-column matrix actually used by the evaluator on a single axis. -/
def cellTable (a : Axis) (k offset : ℕ) (w : Tensor (Vec n)) (u : ℝ) : Tensor (Mat a.cells a.width) :=
  let grid := (knots a offset (.here : Slot [Vec n] _)).eval (.cons w .nil)
  (basisTable a k .here (.next .here)).eval (.cons grid (.cons (fun _ => u) .nil))

/-- Each knot is read at the same offset as in the paper decoder. -/
theorem knot_entry (a : Axis) (offset : ℕ) (w : Tensor (Vec n)) (i : Fin (a.cells+1)) :
    (knots a offset (.here : Slot [Vec n] _)).eval (.cons w .nil) (vecCoord i) =
      vectorEntry w (offset+i.val) := by
  change (∑ j : Coord [n], ((if ((j 0).val : ℤ)-((offset : ℤ)+i.val)=0 then 1 else 0 : ℤ) : ℝ)*w j) = _
  simpa only [Nat.cast_add] using sum_delta_vector w (offset+i.val)

theorem minUnit_eval (env : ∀ {k}, V k → Scalar k) (u : Expr V .real) :
    (minUnit u).eval env = min 1 (max 0 (u.eval env : ℝ)) := by
  let x := (u.eval env : ℝ)
  change (((x+Real.sqrt (x^2))/2+1) - Real.sqrt (((x+Real.sqrt (x^2))/2-1)^2))/2 = _
  simp only [Real.sqrt_sq_eq_abs]
  change _ = min 1 (max 0 x)
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, max_eq_left h]
    norm_num
  · rw [abs_of_nonneg h, max_eq_right h]
    rw [show (x+x)/2=x by ring]
    rcases le_total x 1 with b | b
    · rw [abs_of_nonpos (sub_nonpos.mpr b), min_eq_right b]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr b), min_eq_left b]; ring

/-- To identify a table entry it suffices to interpret the scalar expression
at its two actual knots and at the clamped input. -/
theorem cellTable_entry (a : Axis) (k offset : ℕ) (w : Tensor (Vec n)) (u : ℝ)
    (i : Fin a.cells) (h : Fin a.width) (P : ℝ → Prop)
    (value : ∀ {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
      (cell col : Expr V .int) (lo hi q : Expr V .real),
      cell.eval env = (i.val : ℤ) → col.eval env = (h.val : ℤ) →
      lo.eval env = vectorEntry w (offset+i.val) → hi.eval env = vectorEntry w (offset+(i.val+1)) →
      q.eval env = min 1 (max 0 u) → P ((basis a k cell col lo hi q).eval env)) :
    P (cellTable a k offset w u (pairCoord i h)) := by
  let grid := (knots a offset (.here : Slot [Vec n] _)).eval (.cons w .nil)
  change P (∑ l : Coord [a.cells+1], ∑ r : Coord [a.cells+1], ∑ e : Coord [], _)
  rw [sumVector, Finset.sum_eq_single i.castSucc]
  · rw [sumVector, Finset.sum_eq_single i.succ]
    · let o : Coord [] := fun i => Fin.elim0 i
      rw [Finset.sum_eq_single o]
      · change P ((((if (i.val : ℤ)-i.val=0 then 1 else 0 : ℤ) : ℝ) *
          ((if (i.val+1 : ℕ) - (i.val+1 : ℤ)=0 then 1 else 0 : ℤ) : ℝ)) * _)
        simp only [Nat.cast_add, Nat.cast_one, sub_self, ite_true, Int.cast_one, one_mul]
        apply value <;> first | rfl | exact knot_entry a offset w _ | exact minUnit_eval _ _
      · intro b _ hb
        exact (hb (funext fun i => Fin.elim0 i)).elim
      · simp
    · intro b _ hb
      have ne : (b.val : ℤ) ≠ (i.val : ℤ)+1 := by exact_mod_cast (fun e => hb (Fin.ext e) : b.val ≠ i.val+1)
      apply Finset.sum_eq_zero
      intro e _
      change (_ * ((if (b.val : ℤ)-(i.val+1)=0 then 1 else 0 : ℤ) : ℝ)) * _ = 0
      simp [sub_eq_zero,ne]
    · simp
  · intro b _ hb
    have ne : (b.val : ℤ) ≠ (i.val : ℤ) := by exact_mod_cast (fun e => hb (Fin.ext e) : b.val ≠ i.val)
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro e _
    change (((if (b.val : ℤ)-i.val=0 then 1 else 0 : ℤ) : ℝ) * _) * _ = 0
    simp [sub_eq_zero,ne]
  · simp

private def gate (i j : ℕ) : ℂ := (((if (i : ℤ)-j=0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i=j <;> simp [gate,h,sub_eq_zero,Fin.ext_iff.symm]

set_option maxHeartbeats 1600000 in
/-- The evaluator contracts both univariate tables against the same complex
matrix, independently for every closed cell and every pair of orders. -/
theorem evaluate_contraction (t x : Axis) (dt dx : ℕ) (w : Tensor (Data t x))
    (u v : ℝ) (i : Fin t.cells) (j : Fin x.cells) :
    let c := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    let A := cellTable t dt 0 w u
    let B := cellTable x dx (t.cells+1) w v
    ((evaluate t x dt dx).eval (.cons w (.cons (fun _ => u) (.cons (fun _ => v) .nil)))).get
      .here (pairCoord i j) =
      ∑ p : Fin t.width, ∑ q : Fin x.width, c (pairCoord p q) *
        ((A (pairCoord i p) * B (pairCoord j q) : ℝ) : ℂ) := by
  intro c A B
  let term (s : Coord [t.width,x.width]) (a : Coord [t.cells,t.width]) (b : Coord [x.cells,x.width]) :=
    c s * ((A a*B b : ℝ) : ℂ) * gate i.val (a 0).val * gate (s 0).val (a 1).val *
      gate j.val (b 0).val * gate (s 1).val (b 1).val
  change (∑ s, ∑ a, ∑ b, term s a b) = _
  simp_rw [sumMatrix]
  change (∑ p : Fin t.width, ∑ q : Fin x.width, ∑ r : Fin t.cells, ∑ l : Fin t.width,
    ∑ h : Fin x.cells, ∑ d : Fin x.width, c (pairCoord p q) *
      ((A (pairCoord r l)*B (pairCoord h d) : ℝ) : ℂ) * gate i.val r.val * gate p.val l.val *
        gate j.val h.val * gate q.val d.val) = _
  simp [gate_fin, mul_ite]

end
end AlpogeBuckmaster.Translation.JetSpline
