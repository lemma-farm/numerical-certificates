import Translation.JetSelectedIndex
import Translation.JetBasis
import Translation.JetEvaluation

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
open Breakdown.CellCert.GivenFields (cellIndex xDeriv tDeriv)
open private gate gate_fin from Auxiliary.JetTables
noncomputable section

private theorem indexEval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (a b : Expr V .int) :
    ((indexEq a b : Expr V .real).eval env) = if a.eval env = b.eval env then 1 else 0 := by
  change (↑(if (.sub a b : Expr V .int).eval env = 0 then (1 : ℤ) else 0) : ℝ) = _
  have he : (.sub a b : Expr V .int).eval env = a.eval env-b.eval env := rfl
  simp [he, sub_eq_zero]

private theorem selectedMask_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    {n : ℕ} (i : Fin n) (cell : Expr V .int) (lo hi z : Expr V .real)
    (hc : cell.eval env = (i.val : ℤ)) (gap : lo.eval env < hi.eval env) :
    (selectedMask n cell lo hi z).eval env =
      if (i.val = 0 ∨ lo.eval env ≤ z.eval env) ∧ (i.val = n-1 ∨ z.eval env < hi.eval env)
      then 1 else 0 := by
  let l := lo.eval env
  let h := hi.eval env
  let v := z.eval env
  have left := nonnegativeSide_eval env (z-lo)
  have right := nonnegativeSide_eval env (z-hi)
  change (nonnegativeSide (z-lo)).eval env = if 0 ≤ v-l then 1 else 0 at left
  change (nonnegativeSide (z-hi)).eval env = if 0 ≤ v-h then 1 else 0 at right
  let g₀ : Expr V .real := indexEq cell 0
  let g₁ : Expr V .real := indexEq cell (.integer ((n-1 : ℕ) : ℤ))
  change (nonnegativeSide (z-lo)).eval env +
    g₀.eval env * (1-(nonnegativeSide (z-lo)).eval env) -
      (1-g₁.eval env) * (nonnegativeSide (z-hi)).eval env = _
  have g0 : g₀.eval env = if i.val=0 then 1 else 0 := by
    dsimp only [g₀]
    rw [indexEval, hc]
    change (if (i.val : ℤ) = 0 then (1:ℝ) else 0) = _
    simp
  have g1 : g₁.eval env = if i.val=n-1 then 1 else 0 := by
    dsimp only [g₁]
    rw [indexEval, hc]
    change (if (i.val : ℤ) = ((n-1 : ℕ) : ℤ) then (1:ℝ) else 0) = _
    simp
  rw [left,right,g0,g1]
  change l < h at gap
  simp only [sub_nonneg]
  change _ = if (i.val=0 ∨ l ≤ v) ∧ (i.val=n-1 ∨ v < h) then 1 else 0
  by_cases hbefore : v < l
  · have hv : v < h := hbefore.trans gap
    by_cases hzero : i.val=0 <;> simp [hzero,hbefore.not_ge,hv,hv.not_ge]
  · by_cases hv : v < h
    · simp [le_of_not_gt hbefore,hv,hv.not_ge]
    · by_cases hend : i.val=n-1 <;> simp [le_of_not_gt hbefore,le_of_not_gt hv,hend,hv]

private theorem activeBasis_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (a : Axis) (order : ℕ) (A : JetAxis) (depth : A.depth=a.depth) (bubbles : A.bubbleCount=a.bubbles)
    (i : Fin a.cells) (d : a.Dof) (cell col : Expr V .int) (lo hi z : Expr V .real)
    (hc : cell.eval env = (i.val : ℤ)) (hd : col.eval env = ((a.address d).val : ℤ))
    (hl : A.breaks.getD i.val 0 = lo.eval env) (hr : A.breaks.getD (i.val+1) 0 = hi.eval env)
    (gap : (lo.eval env : ℝ) < hi.eval env) :
    ((((selectedMask a.cells cell lo hi z *
        basis a order cell col lo hi ((z-lo)/(hi-lo))).eval env : ℝ) : ℂ)) =
      if (i.val=0 ∨ lo.eval env ≤ z.eval env) ∧ (i.val=a.cells-1 ∨ z.eval env < hi.eval env) then
        (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (z.eval env : ℂ)
      else 0 := by
  let l := lo.eval env
  let h := hi.eval env
  let v := z.eval env
  have base := basis_derivative env a order i d A depth bubbles cell col lo hi ((z-lo)/(hi-lo))
    hc hd hl hr gap.ne'
  have point : l+(h-l)*((v-l)/(h-l)) = v := by
    have den : h-l ≠ 0 := sub_ne_zero.mpr gap.ne'
    field_simp
    ring
  change (↑((basis a order cell col lo hi ((z-lo)/(hi-lo))).eval env : ℝ) : ℂ) =
    (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (↑(l+(h-l)*((v-l)/(h-l))) : ℂ) at base
  change (((((selectedMask a.cells cell lo hi z).eval env : ℝ) *
    (basis a order cell col lo hi ((z-lo)/(hi-lo))).eval env : ℝ)) : ℂ) = _
  rw [Complex.ofReal_mul, selectedMask_eval env i cell lo hi z hc gap, base, point]
  split_ifs <;> simp [v]

def selectedTable (a : Axis) (order offset : ℕ) (w : Tensor (Vec n)) (z : ℝ) :
    Tensor (Vec a.width) :=
  let grid := (knots a offset (.here : Slot [Vec n] _)).eval (.cons w .nil)
  (selectedBasis a order .here (.next .here)).eval (.cons grid (.cons (fun _ => z) .nil))

set_option maxHeartbeats 1100000 in
private theorem selectedTable_sum (a : Axis) (order offset : ℕ) (w : Tensor (Vec n)) (z : ℝ)
    (d : a.Dof) (sorted : (a.decode w offset).breaks.Pairwise (· < ·)) :
    let A := a.decode w offset
    let x (i : Fin (a.cells+1)) := vectorEntry w (offset+i.val)
    ((selectedTable a order offset w z (vecCoord (a.address d)) : ℝ) : ℂ) =
      ∑ i : Fin a.cells, if (i.val=0 ∨ x i.castSucc ≤ z) ∧ (i.val=a.cells-1 ∨ z < x i.succ) then
        (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (z : ℂ)
      else 0 := by
  intro A x
  have mono : StrictMono x := List.pairwise_ofFn.mp sorted
  have kn (b : Fin (a.cells+1)) : A.breaks.getD b.val 0 = x b := axis_knot a w offset b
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
        change _ = if (i.val=0 ∨ vectorEntry w (offset+i.castSucc.val) ≤ z) ∧
          (i.val=a.cells-1 ∨ z < vectorEntry w (offset+i.succ.val)) then
          (derivative^[order] (A.dofPoly i.val (a.paperDof d))).eval (z : ℂ) else 0
        rw [← knot_entry a offset w i.succ, ← knot_entry a offset w i.castSucc]
        refine activeBasis_eval (V := Variable [a.width] [Vec (a.cells+1),Vec (a.cells+1),R0]) _
          a order A rfl rfl i d (.var (.inputAxis .here 0)) (.var (.outputAxis 0))
          (.var (.entry .here)) (.var (.entry (.next .here))) (.var (.entry (.next (.next .here))))
          rfl rfl ((kn i.castSucc).trans (knot_entry a offset w i.castSucc).symm)
          ((kn i.succ).trans (knot_entry a offset w i.succ).symm) ?_
        exact lt_of_eq_of_lt (knot_entry a offset w i.castSucc)
          ((mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).trans_eq (knot_entry a offset w i.succ).symm)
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

private theorem selectedTable_entry (a : Axis) (order offset : ℕ) (w : Tensor (Vec n)) (z : ℝ)
    (d : a.Dof) (i : Fin a.cells) (sorted : (a.decode w offset).breaks.Pairwise (· < ·))
    (active : ∀ j : Fin a.cells, (j.val=0 ∨ vectorEntry w (offset+j.castSucc.val) ≤ z) ∧
      (j.val=a.cells-1 ∨ z < vectorEntry w (offset+j.succ.val)) ↔ j = i) :
    ((selectedTable a order offset w z (vecCoord (a.address d)) : ℝ) : ℂ) =
      (derivative^[order] ((a.decode w offset).dofPoly i.val (a.paperDof d))).eval (z : ℂ) := by
  rw [selectedTable_sum a order offset w z d sorted]
  simp_rw [active]
  simp

private theorem selected_contraction (t x : Axis) (dt dx : ℕ) (w : Tensor (Data t x)) (r z : ℝ) :
    let T := selectedTable t dt 0 w r
    let X := selectedTable x dx (t.cells+1) w z
    let C := (coefficients t x (.here : Slot [Data t x] _)).eval (.cons w .nil)
    ((selectedDerivative t x dt dx).eval (.cons w (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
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

/-- Exact evaluation on sorted physical axes at every coordinate. The cell
polynomial may be extrapolated past the outside knots, as in the paper. -/
theorem selectedDerivative_eval (t x : Axis) (dt dx : ℕ) (w : Tensor (Data t x)) (r z : ℝ)
    (rt : 0 < t.cells) (xt : 0 < x.cells)
    (radial : (t.decode w 0).breaks.Pairwise (· < ·))
    (height : (x.decode w (t.cells+1)).breaks.Pairwise (· < ·)) :
    let H := decode t x w
    let P := H.toSpline.piece (cellIndex H.tAxis.breaks r) (cellIndex H.xAxis.breaks z)
    ((selectedDerivative t x dt dx).eval (.cons w (.cons (fun _ => r) (.cons (fun _ => z) .nil)))).get
        .here (fun i => Fin.elim0 i) =
      MvPolynomial.eval ![(r : ℂ),(z : ℂ)] (xDeriv dx (tDeriv dt P)) := by
  intro H P
  obtain ⟨i,ii,hi⟩ := selected_axis t w 0 rt radial r
  obtain ⟨j,ij,hj⟩ := selected_axis x w (t.cells+1) xt height z
  rw [selected_contraction]
  change cellIndex H.tAxis.breaks r = i.val at ii
  change cellIndex H.xAxis.breaks z = j.val at ij
  dsimp only [P]
  rw [ii, ij]
  simp only [Breakdown.CertCell.GivenShape.JetSpline.toSpline, tDeriv, xDeriv, iterate_pderiv_sum,
    embedFirst, embedSecond, mixed_pderiv_separated (show (0 : Fin 2) ≠ 1 by decide),
    map_sum, map_mul, MvPolynomial.eval_C, eval_axis_polynomial]
  have rows (f : JetDof → ℂ) : (∑ p ∈ H.tAxis.dofs, f p) = ∑ p : t.Dof, f (t.paperDof p) :=
    sum_paperDof t w 0 f
  have cols (f : JetDof → ℂ) : (∑ q ∈ H.xAxis.dofs, f q) = ∑ q : x.Dof, f (x.paperDof q) :=
    sum_paperDof x w (t.cells+1) f
  rw [← t.address.sum_comp, rows]
  apply Finset.sum_congr rfl
  intro p _
  rw [← x.address.sum_comp, cols]
  apply Finset.sum_congr rfl
  intro q _
  rw [← decode_coef_eq_table w (t.paperDof p) (x.paperDof q) _ _
      (index_paperDof t p) (index_paperDof x q),
    Complex.ofReal_mul, selectedTable_entry t dt 0 w r p i radial hi,
    selectedTable_entry x dx (t.cells+1) w z q j height hj]
  exact (mul_assoc _ _ _).symm

end
end AlpogeBuckmaster.Translation.JetSpline
