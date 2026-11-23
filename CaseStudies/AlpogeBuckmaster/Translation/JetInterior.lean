import Certificate.JetInterior
import Translation.JetEvaluation

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
open Breakdown.CellCert.GivenFields (cellIndex xDeriv tDeriv)
open private gate gate_fin from Auxiliary.JetTables
noncomputable section

theorem positiveSide_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k) (u : Expr V .real)
    (h : u.eval env ≠ 0) : (positiveSide u).eval env = if 0 < u.eval env then 1 else 0 := by
  let w := u.eval env
  change ((((1 : ℤ) : ℝ) + w / Real.sqrt (w^2))/((2 : ℤ) : ℝ)) = _
  change w ≠ 0 at h
  change _ = if 0 < w then 1 else 0
  rw [Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne h with neg | pos
  · rw [abs_of_neg neg, div_neg, div_self neg.ne]
    norm_num [neg.not_gt]
  · rw [abs_of_pos pos, div_self pos.ne']
    norm_num [pos]

def interiorTable (a : Axis) (order offset : ℕ) (w : Tensor (Vec n)) (z : ℝ) :
    Tensor (Vec a.width) :=
  let grid := (knots a offset (.here : Slot [Vec n] _)).eval (.cons w .nil)
  (interiorBasis a order .here (.next .here)).eval (.cons grid (.cons (fun _ => z) .nil))

private theorem activeBasis_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (a : Axis) (order : ℕ) (A : JetAxis) (depth : A.depth=a.depth) (bubbles : A.bubbleCount=a.bubbles)
    (i : Fin a.cells) (d : a.Dof) (cell col : Expr V .int) (lo hi z : Expr V .real)
    (hc : cell.eval env = (i.val : ℤ)) (hd : col.eval env = ((a.address d).val : ℤ))
    (hl : A.breaks.getD i.val 0 = lo.eval env) (hr : A.breaks.getD (i.val+1) 0 = hi.eval env)
    (gap : (lo.eval env : ℝ) < hi.eval env)
    (noLo : z.eval env ≠ lo.eval env) (noHi : z.eval env ≠ hi.eval env) :
    ((((positiveSide (z-lo)-positiveSide (z-hi)) *
        basis a order cell col lo hi ((z-lo)/(hi-lo))).eval env : ℝ) : ℂ) =
      if lo.eval env < z.eval env ∧ z.eval env < hi.eval env then
        (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (z.eval env : ℂ)
      else 0 := by
  let l := lo.eval env
  let h := hi.eval env
  let v := z.eval env
  have left := positiveSide_eval env (z-lo) (sub_ne_zero.mpr noLo)
  have right := positiveSide_eval env (z-hi) (sub_ne_zero.mpr noHi)
  change (positiveSide (z-lo)).eval env = if 0 < v-l then 1 else 0 at left
  change (positiveSide (z-hi)).eval env = if 0 < v-h then 1 else 0 at right
  have base := basis_derivative env a order i d A depth bubbles cell col lo hi ((z-lo)/(hi-lo))
    hc hd hl hr gap.ne'
  have point : l+(h-l)*((v-l)/(h-l)) = v := by
    have den : h-l ≠ 0 := sub_ne_zero.mpr gap.ne'
    field_simp
    ring
  change (↑((basis a order cell col lo hi ((z-lo)/(hi-lo))).eval env : ℝ) : ℂ) =
    (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (↑(l+(h-l)*((v-l)/(h-l))) : ℂ) at base
  change (((((positiveSide (z-lo)).eval env : ℝ) - (positiveSide (z-hi)).eval env) *
    (basis a order cell col lo hi ((z-lo)/(hi-lo))).eval env : ℝ) : ℂ) = _
  rw [Complex.ofReal_mul, left, right, base, point]
  change _ = if l<v ∧ v<h then _ else 0
  change v ≠ l at noLo
  change v ≠ h at noHi
  change l < h at gap
  rcases lt_or_gt_of_ne noLo with before | start
  · simp [sub_pos, before.not_gt, (before.trans gap).not_gt]
  · rcases lt_or_gt_of_ne noHi with inside | after
    · simp [sub_pos, start, inside, inside.not_gt, v]
    · simp [sub_pos, start, after, after.not_gt]

set_option maxHeartbeats 1100000 in
private theorem interiorTable_sum (a : Axis) (order offset : ℕ) (w : Tensor (Vec n)) (z : ℝ)
    (d : a.Dof) (sorted : (a.decode w offset).breaks.Pairwise (· < ·))
    (away : z ∉ (a.decode w offset).breaks) :
    let A := a.decode w offset
    let x (i : Fin (a.cells+1)) := vectorEntry w (offset+i.val)
    ((interiorTable a order offset w z (vecCoord (a.address d)) : ℝ) : ℂ) =
      ∑ i : Fin a.cells, if x i.castSucc < z ∧ z < x i.succ then
        (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (z : ℂ)
      else 0 := by
  intro A x
  have mono : StrictMono x := List.pairwise_ofFn.mp sorted
  have kn (b : Fin (a.cells+1)) : A.breaks.getD b.val 0 = x b := axis_knot a w offset b
  have noKnot (b : Fin (a.cells+1)) : z ≠ x b := by
    intro eq
    exact away (List.mem_ofFn.mpr ⟨b,eq.symm⟩)
  change ((∑ l : Coord [a.cells+1], ∑ r : Coord [a.cells+1], ∑ e : Coord [], _ : ℝ) : ℂ) = _
  rw [sumVector, Fin.sum_univ_castSucc, Complex.ofReal_add, Complex.ofReal_sum]
  conv_rhs => rw [← add_zero (∑ i : Fin a.cells, _)]
  apply congrArg₂ (·+·)
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sumVector, Finset.sum_eq_single i.succ]
    · let o : Coord [] := fun j => Fin.elim0 j
      rw [Finset.sum_eq_single o]
      · change (↑((((if ((i.val+1 : ℕ) : ℤ)-(i.val+1)=0 then 1 else 0 : ℤ) : ℝ))*_) : ℂ) = _
        simp only [Nat.cast_add, Nat.cast_one, sub_self, ite_true, Int.cast_one, one_mul]
        change _ = if vectorEntry w (offset+i.castSucc.val) < z ∧ z < vectorEntry w (offset+i.succ.val) then
          (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (z : ℂ) else 0
        rw [← knot_entry a offset w i.succ, ← knot_entry a offset w i.castSucc]
        refine activeBasis_eval (V := Variable [a.width] [Vec (a.cells+1),Vec (a.cells+1),R0]) _
          a order A rfl rfl i d (.var (.inputAxis .here 0)) (.var (.outputAxis 0))
          (.var (.entry .here)) (.var (.entry (.next .here))) (.var (.entry (.next (.next .here))))
          rfl rfl ((kn i.castSucc).trans (knot_entry a offset w i.castSucc).symm)
          ((kn i.succ).trans (knot_entry a offset w i.succ).symm) ?_ ?_ ?_
        · exact lt_of_eq_of_lt (knot_entry a offset w i.castSucc)
            ((mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).trans_eq (knot_entry a offset w i.succ).symm)
        · exact fun e => noKnot i.castSucc (e.trans (knot_entry a offset w i.castSucc))
        · exact fun e => noKnot i.succ (e.trans (knot_entry a offset w i.succ))
      · intro b _ hb
        exact (hb (funext fun j => Fin.elim0 j)).elim
      · simp
    · intro b _ hb
      have ne : (b.val : ℤ) ≠ (i.val : ℤ)+1 := by
        exact_mod_cast (fun e => hb (Fin.ext e) : b.val ≠ i.val+1)
      apply Finset.sum_eq_zero
      intro e _
      change (((if (b.val : ℤ)-(i.val+1)=0 then 1 else 0 : ℤ) : ℝ)) * _ = 0
      simp [sub_eq_zero,ne]
    · simp
  · apply Complex.ofReal_eq_zero.mpr
    apply Finset.sum_eq_zero
    intro r _
    apply Finset.sum_eq_zero
    intro e _
    have ne : ((r 0).val : ℤ) - (a.cells+1) ≠ 0 := by
      have bound : (r 0).val < a.cells+1 := (r 0).isLt
      omega
    change (((if ((r 0).val : ℤ)-(a.cells+1)=0 then 1 else 0 : ℤ) : ℝ))*_ = 0
    simp [ne]

theorem interiorTable_entry (a : Axis) (order offset : ℕ) (w : Tensor (Vec n)) (z : ℝ)
    (d : a.Dof) (i : Fin a.cells) (sorted : (a.decode w offset).breaks.Pairwise (· < ·))
    (away : z ∉ (a.decode w offset).breaks)
    (lower : (a.decode w offset).breaks.getD i.val 0 ≤ z)
    (upper : z ≤ (a.decode w offset).breaks.getD (i.val+1) 0) :
    ((interiorTable a order offset w z (vecCoord (a.address d)) : ℝ) : ℂ) =
      (derivative^[order] ((a.decode w offset).dofPoly i.val (a.paperDof d))).eval (z : ℂ) := by
  let x (j : Fin (a.cells+1)) := vectorEntry w (offset+j.val)
  have mono : StrictMono x := List.pairwise_ofFn.mp sorted
  have miss (j : Fin (a.cells+1)) : z ≠ x j := by
    intro e
    exact away (List.mem_ofFn.mpr ⟨j,e.symm⟩)
  have hL : x i.castSucc < z := by
    apply lt_of_le_of_ne _ (miss i.castSucc).symm
    change vectorEntry w (offset+i.castSucc.val) ≤ z
    rw [← axis_knot a w offset i.castSucc]
    exact lower
  have hU : z < x i.succ := by
    apply lt_of_le_of_ne _ (miss i.succ)
    change z ≤ vectorEntry w (offset+i.succ.val)
    rw [← axis_knot a w offset i.succ]
    exact upper
  rw [interiorTable_sum a order offset w z d sorted away]
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left ⟨hL,hU⟩
  · intro j _ ne
    apply ite_eq_right
    intro h
    rcases lt_or_gt_of_ne ne with lt | gt
    · have e : j.succ ≤ i.castSucc := by change j.val+1 ≤ i.val; exact lt
      exact h.2.not_ge ((mono.monotone e).trans hL.le)
    · have e : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; exact gt
      exact h.1.not_ge (hU.le.trans (mono.monotone e))
  · simp

private theorem interior_contraction (t x : Axis) (dt dx : ℕ) (w : Tensor (Data t x)) (r z : ℝ) :
    let T := interiorTable t dt 0 w r
    let X := interiorTable x dx (t.cells+1) w z
    let C := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    ((interiorDerivative t x dt dx).eval (.cons w (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
      .here (fun i => Fin.elim0 i) =
      ∑ p : Fin t.width, ∑ q : Fin x.width, C (pairCoord p q) *
        ((T (vecCoord p) * X (vecCoord q) : ℝ) : ℂ) := by
  intro T X C
  change (∑ u : Coord [t.width,x.width], ∑ v : Coord [t.width], ∑ s : Coord [x.width],
    C u * ((T v*X s : ℝ) : ℂ) * gate (u 0).val (v 0).val * gate (u 1).val (s 0).val) = _
  simp_rw [sumMatrix, sumVector]
  change (∑ p : Fin t.width, ∑ q : Fin x.width, ∑ a : Fin t.width, ∑ b : Fin x.width,
    C (pairCoord p q) * ((T (vecCoord a)*X (vecCoord b) : ℝ) : ℂ) * gate p.val a.val * gate q.val b.val) = _
  simp [gate_fin, mul_ite]

/-- The point contraction reads the actual selected partial, with no seed,
cell index or basis values supplied by the witness. -/
theorem interiorDerivative_eval (t x : Axis) (dt dx : ℕ) (w : (mesh t x).witness) (r z : ℝ)
    (hr : r ∈ Set.Icc 0 1) (hz : z ∈ Set.Icc (-1) 1)
    (noR : r ∉ (decode t x w.val).tAxis.breaks) (noZ : z ∉ (decode t x w.val).xAxis.breaks) :
    let H := decode t x w.val
    let P := H.toSpline.piece (cellIndex H.tAxis.breaks r) (cellIndex H.xAxis.breaks z)
    ((interiorDerivative t x dt dx).eval (.cons w.val (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
        .here (fun i => Fin.elim0 i) =
      MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (xDeriv dx (tDeriv dt P)) := by
  intro H P
  obtain ⟨ht,hx⟩ := decoded_axes t x w
  obtain ⟨i,ii,li,hi⟩ := selected_cell t w.val 0 0 1 r ht zero_lt_one hr
  obtain ⟨j,ij,lj,hj⟩ := selected_cell x w.val (t.cells+1) (-1) 1 z hx (by norm_num) hz
  rw [interior_contraction]
  change cellIndex H.tAxis.breaks r = i.val at ii
  change cellIndex H.xAxis.breaks z = j.val at ij
  dsimp only [P]
  rw [ii, ij]
  simp only [Breakdown.CertCell.GivenShape.JetSpline.toSpline, tDeriv, xDeriv, iterate_pderiv_sum,
    embedFirst, embedSecond, mixed_pderiv_separated (show (0 : Fin 2) ≠ 1 by decide),
    map_sum, map_mul, MvPolynomial.eval_C, eval_axis_polynomial]
  have rows (f : JetDof → ℂ) : (∑ p ∈ H.tAxis.dofs, f p) = ∑ p : t.Dof, f (t.paperDof p) :=
    sum_paperDof t w.val 0 f
  have cols (f : JetDof → ℂ) : (∑ q ∈ H.xAxis.dofs, f q) = ∑ q : x.Dof, f (x.paperDof q) :=
    sum_paperDof x w.val (t.cells+1) f
  rw [← t.address.sum_comp, rows]
  apply Finset.sum_congr rfl
  intro p _
  rw [← x.address.sum_comp, cols]
  apply Finset.sum_congr rfl
  intro q _
  rw [← decode_coef_eq_table w.val (t.paperDof p) (x.paperDof q) _ _
      (index_paperDof t p) (index_paperDof x q),
    Complex.ofReal_mul, interiorTable_entry t dt 0 w.val r p i ht.sorted noR li hi,
    interiorTable_entry x dx (t.cells+1) w.val z q j hx.sorted noZ lj hj]
  exact (mul_assoc _ _ _).symm

end
end AlpogeBuckmaster.Translation.JetSpline
