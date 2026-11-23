import Auxiliary.JetTables
import Translation.JetCellBasis
import Translation.JetCellSelection
import Translation.JetJoins
import NumericalCertificates.Auxiliary.ClampedCells
namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
noncomputable section

/-- The univariate two-row table contracted by the profile's point evaluator. -/
def pointTable (a : Axis) (offset : ℕ) (w : Tensor (Vec n)) (z : ℝ) : Tensor (Mat 2 a.width) :=
  let grid := (knots a offset (.here : Slot [Vec n] _)).eval (.cons w .nil)
  (pointBasis a .here (.next .here)).eval (.cons grid (.cons (fun _ => z) .nil))

private theorem clamped_physical {l h : ℝ} (gap : l < h) (z : ℝ) :
    l + (h-l)*min 1 (max 0 ((z-l)/(h-l))) = min h (max l z) := by
  have pos := sub_pos.mpr gap
  rcases le_total z l with before | inside
  · simp [max_eq_left before, min_eq_right gap.le, max_eq_left (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr before) pos.le)]
  · rw [max_eq_right inside, max_eq_right (div_nonneg (sub_nonneg.mpr inside) pos.le)]
    rcases le_total z h with mid | after
    · rw [min_eq_right mid, min_eq_right ((div_le_one pos).mpr (sub_le_sub_right mid _))]
      field_simp
      ring
    · rw [min_eq_left after, min_eq_left ((one_le_div pos).mpr (sub_le_sub_right after _))]
      ring

private def traceAt (A : JetAxis) (q : JetDof) (k : Fin 2) (i : ℕ) (z : ℝ) : ℂ :=
  (derivative^[k.val] (A.dofPoly i q)).eval (z : ℂ)

private theorem basis_increment {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (a : Axis) (A : JetAxis) (depth : A.depth=a.depth) (bubbles : A.bubbleCount=a.bubbles)
    (i : Fin a.cells) (d : a.Dof) (k : Fin 2) (cell col : Expr V .int)
    (lo hi z : Expr V .real) (hc : cell.eval env = (i.val : ℤ))
    (hd : col.eval env = ((a.address d).val : ℤ))
    (hl : A.breaks.getD i.val 0 = lo.eval env) (hr : A.breaks.getD (i.val+1) 0 = hi.eval env)
    (gap : (lo.eval env : ℝ) < hi.eval env) :
    let u := minUnit ((z-lo)/(hi-lo))
    let f := traceAt A (a.paperDof d) k i.val
    (((basis a k.val cell col lo hi u - (1-δ[cell, 0]) * basis a k.val cell col lo hi 0).eval env : ℝ) : ℂ) =
      f (min (hi.eval env) (max (lo.eval env) (z.eval env))) -
        (if i.val = 0 then 0 else f (lo.eval env)) := by
  intro u f
  have atQ := basis_derivative env a k.val i d A depth bubbles cell col lo hi u hc hd hl hr gap.ne'
  have atL := basis_derivative env a k.val i d A depth bubbles cell col lo hi 0 hc hd hl hr gap.ne'
  change (↑((basis a k.val cell col lo hi u).eval env - (1 - ↑(if cell.eval env - (0 : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
    (basis a k.val cell col lo hi 0).eval env : ℝ) : ℂ) = _
  have hu : u.eval env = min 1 (max 0 ((z.eval env-lo.eval env)/(hi.eval env-lo.eval env) : ℝ)) :=
    minUnit_eval env _
  rw [hu, clamped_physical gap] at atQ
  change _ = (derivative^[k.val] _).eval (↑(lo.eval env + (hi.eval env-lo.eval env)*0 : ℝ) : ℂ) at atL
  rw [mul_zero, add_zero] at atL
  by_cases h : i.val = 0 <;> simp [hc, h, atQ, atL, f, traceAt]

set_option maxHeartbeats 1400000 in
private theorem pointTable_sum (a : Axis) (offset : ℕ) (w : Tensor (Vec n)) (z : ℝ)
    (k : Fin 2) (d : a.Dof) (A : JetAxis) (depth : A.depth=a.depth) (bubbles : A.bubbleCount=a.bubbles)
    (kn : ∀ i : Fin (a.cells+1), A.breaks.getD i.val 0 = vectorEntry w (offset+i.val))
    (mono : StrictMono (fun i : Fin (a.cells+1) => vectorEntry w (offset+i.val))) :
    let x (i : Fin (a.cells+1)) := vectorEntry w (offset+i.val)
    let f (i : Fin a.cells) := traceAt A (a.paperDof d) k i.val
    ((pointTable a offset w z (pairCoord k (a.address d)) : ℝ) : ℂ) =
      ∑ i : Fin a.cells, (f i (min (x i.succ) (max (x i.castSucc) z)) -
        (if i.val=0 then 0 else f i (x i.castSucc))) := by
  intro x f
  change ((∑ l : Coord [a.cells+1], ∑ r : Coord [a.cells+1], ∑ e : Coord [], _ : ℝ) : ℂ) = _
  rw [sumVector, Fin.sum_univ_castSucc]
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  conv_rhs => rw [← add_zero (∑ i : Fin a.cells, _)]
  apply congrArg₂ (·+·)
  ·
    apply Finset.sum_congr rfl
    intro i _
    rw [sumVector, Finset.sum_eq_single i.succ]
    · let o : Coord [] := fun j => Fin.elim0 j
      rw [Finset.sum_eq_single o]
      · change (↑((((if ((i.val+1 : ℕ) : ℤ)-(i.val+1)=0 then 1 else 0 : ℤ) : ℝ)) *
          (((if (k.val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ)*_ +
           ((if (k.val : ℤ)-1=0 then 1 else 0 : ℤ) : ℝ)*_) : ℝ) : ℂ) = _
        simp only [Nat.cast_add, Nat.cast_one, sub_self, ite_true, Int.cast_one, one_mul]
        have reduce (r : Fin 2) (v0 v1 : ℝ) :
            ((if (r.val : ℤ)-0=0 then 1 else 0 : ℤ) : ℝ)*v0 +
            ((if (r.val : ℤ)-1=0 then 1 else 0 : ℤ) : ℝ)*v1 =
              if r.val=0 then v0 else v1 := by fin_cases r <;> norm_num
        rw [reduce]
        change _ = traceAt A (a.paperDof d) k i.val
          (min (vectorEntry w (offset+i.succ.val)) (max (vectorEntry w (offset+i.castSucc.val)) z)) -
          (if i.val=0 then 0 else traceAt A (a.paperDof d) k i.val (vectorEntry w (offset+i.castSucc.val)))
        rw [← knot_entry a offset w i.succ, ← knot_entry a offset w i.castSucc]
        fin_cases k <;> simp only [ite_true, one_ne_zero, ite_false]
        all_goals
          first
          | refine basis_increment (V := Variable [2,a.width] [Vec (a.cells+1),Vec (a.cells+1),R0])
              _ a A depth bubbles i d 0 (.var (.inputAxis .here 0)) (.var (.outputAxis 1))
              (.var (.entry .here)) (.var (.entry (.next .here)))
              (.var (.entry (.next (.next .here)))) ?_ ?_ ?_ ?_ ?_
          | refine basis_increment (V := Variable [2,a.width] [Vec (a.cells+1),Vec (a.cells+1),R0])
              _ a A depth bubbles i d 1 (.var (.inputAxis .here 0)) (.var (.outputAxis 1))
              (.var (.entry .here)) (.var (.entry (.next .here)))
              (.var (.entry (.next (.next .here)))) ?_ ?_ ?_ ?_ ?_
        all_goals
          first
          | rfl
          | exact (kn i.castSucc).trans (knot_entry a offset w i.castSucc).symm
          | exact (kn i.succ).trans (knot_entry a offset w i.succ).symm
          | exact lt_of_eq_of_lt (knot_entry a offset w i.castSucc)
              ((mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).trans_eq (knot_entry a offset w i.succ).symm)
      · intro b _ hb
        exact (hb (funext fun j => Fin.elim0 j)).elim
      · simp
    · intro b _ hb
      have ne : (b.val : ℤ) ≠ (i.val : ℤ)+1 := by exact_mod_cast (fun e => hb (Fin.ext e) : b.val ≠ i.val+1)
      apply Finset.sum_eq_zero
      intro e _
      change (((if (b.val : ℤ)-(i.val+1)=0 then 1 else 0 : ℤ) : ℝ)) * _ = 0
      simp [sub_eq_zero,ne]
    · simp
  apply Complex.ofReal_eq_zero.mpr
  apply Finset.sum_eq_zero
  intro r _
  apply Finset.sum_eq_zero
  intro e _
  have ne : ((r 0).val : ℤ) ≠ (a.cells : ℤ)+1 := by
    have bound : (r 0).val < a.cells+1 := (r 0).isLt
    omega
  change (((if ((r 0).val : ℤ)-(a.cells+1)=0 then 1 else 0 : ℤ) : ℝ)) * _ = 0
  simp [sub_eq_zero,ne]

/-- The table used by the profile at a physical coordinate agrees with the
paper on every containing cell, including either choice at a shared knot. -/
theorem pointTable_on_cell (a : Axis) (offset : ℕ) (w : Tensor (Vec n)) (z : ℝ)
    (order : 1 ≤ a.order) (k : Fin 2) (d : a.Dof) (j : Fin a.cells)
    (sorted : (a.decode w offset).breaks.Pairwise (· < ·))
    (lo : (a.decode w offset).breaks.getD j.val 0 ≤ z)
    (hi : z ≤ (a.decode w offset).breaks.getD (j.val+1) 0) :
    ((pointTable a offset w z (pairCoord k (a.address d)) : ℝ) : ℂ) =
      (derivative^[k.val] ((a.decode w offset).dofPoly j.val (a.paperDof d))).eval (z : ℂ) := by
  let A := a.decode w offset
  let x (b : Fin (a.cells+1)) := vectorEntry w (offset+b.val)
  have mono : StrictMono x := List.pairwise_ofFn.mp sorted
  have kn (b : Fin (a.cells+1)) : A.breaks.getD b.val 0 = x b := axis_knot a w offset b
  have ends (i : Fin a.cells) := dofPoly_endpoints A i.val (a.paperDof d) k
    (show 2 ≤ a.order+1 by omega)
    (show A.breaks.getD i.val 0 ≠ A.breaks.getD (i.val+1) 0 by
      exact fun h => (mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
        ((kn i.castSucc).symm.trans (h.trans (kn i.succ))))
  rw [pointTable_sum a offset w z k d A rfl rfl kn mono]
  apply sum_clamped_cell_increments x mono.monotone (fun i => traceAt A (a.paperDof d) k i.val)
    (fun b => nodeTrace (a.paperDof d) b.val k) _ _ j z ((kn j.castSucc) ▸ lo) ((kn j.succ) ▸ hi)
  · intro i
    exact (kn i.castSucc) ▸ (ends i).1
  · intro i
    exact (kn i.succ) ▸ (ends i).2
end
end AlpogeBuckmaster.Translation.JetSpline
