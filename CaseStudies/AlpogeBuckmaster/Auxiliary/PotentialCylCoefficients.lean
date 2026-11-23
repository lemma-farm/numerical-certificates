import Auxiliary.PotentialCylGeometry
import Translation.JetCoefficients
import Translation.JetIndices

namespace AlpogeBuckmaster.Translation.PotentialCyl

open NumericalCertificates RealNode Breakdown.CertCell.GivenShape
open JetSpline (Axis)
open private indexMask radialForbidden heightForbidden outside zeroMargin zeroChecks splineChecks
  from Certificate.PotentialCyl
open private lookup from NumericalCertificates.Real
noncomputable section

private theorem indexMask_eval (n : ℕ) (blocked : ℕ → Bool) (d : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (i : Fin n) (hd : d.eval env = (i.val : ℤ)) :
    (indexMask n blocked d).eval env = if blocked i.val then 1 else 0 := by
  rw [indexMask, Expr.eval_sumRange, Finset.sum_eq_single_of_mem i.val (Finset.mem_range.mpr i.isLt)]
  · cases blocked i.val <;> simp [indexEq, Expr.fromInteger, Expr.eval, HSub.hSub, Sub.sub, hd]
    exact Int.sub_self _
  · intro j _ hji
    have different : (i.val : ℤ) ≠ j := by exact_mod_cast Ne.symm hji
    cases blocked j <;> simp [indexEq, Expr.fromInteger, Expr.eval, HSub.hSub, Sub.sub, hd]
    exact fun h => different (Int.sub_eq_zero.mp h)

private def gate (i j : Fin n) : ℝ := ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

private theorem zeroMargin_eval (t x : Axis) (tCut xLo xHi : ℕ)
    (c : Slot Γ ⟨.complex,[t.width,x.width]⟩) (e : Slot Γ R0) (env : Tuple Tensor Γ)
    (ε : ℝ) (he : env.get e = scalar ε) (i : Fin t.width) (j : Fin x.width) :
    (zeroMargin t x tCut xLo xHi c e).eval env (pairCoord i j) =
      ε - ((if radialForbidden t tCut i.val then 1 else 0) +
        (if heightForbidden x xLo xHi j.val then 1 else 0)) * ‖env.get c (pairCoord i j)‖ := by
  let vars (u : Coord [t.width,x.width]) (o : Coord []) {k : Kind}
      (v : Variable [t.width,x.width] [⟨.complex,[t.width,x.width]⟩, R0] k) : Scalar k :=
    lookup (pairCoord i j) (.cons u (.cons o .nil)) (.cons (env.get c) (.cons (env.get e) .nil)) v
  have row (u) (o) :
      (indexMask t.width (radialForbidden t tCut) (.var (.outputAxis 0))).eval (@vars u o) =
        if radialForbidden t tCut i.val then 1 else 0 := indexMask_eval _ _ _ _ i rfl
  have col (u) (o) :
      (indexMask x.width (heightForbidden x xLo xHi) (.var (.outputAxis 1))).eval (@vars u o) =
        if heightForbidden x xLo xHi j.val then 1 else 0 := indexMask_eval _ _ _ _ j rfl
  change (∑ u : Coord [t.width,x.width], ∑ o : Coord [],
    (env.get e o -
      ((indexMask t.width (radialForbidden t tCut) (.var (.outputAxis 0))).eval (@vars u o) +
       (indexMask x.width (heightForbidden x xLo xHi) (.var (.outputAxis 1))).eval (@vars u o)) *
      Real.sqrt ((env.get c u).re ^ 2 + (env.get c u).im ^ 2)) * gate i (u 0) * gate j (u 1)) = _
  simp only [row, col, he, scalar, sumMatrix]
  change (∑ a : Fin t.width, ∑ b : Fin x.width, ∑ _ : Coord [],
    (ε - ((if radialForbidden t tCut i.val then (1 : ℝ) else 0) +
       (if heightForbidden x xLo xHi j.val then (1 : ℝ) else 0)) *
      Real.sqrt ((env.get c (pairCoord a b)).re ^ 2 + (env.get c (pairCoord a b)).im ^ 2)) *
      gate i a * gate j b) = _
  simp [Coord, gate_eq, mul_ite, Complex.norm_def, Complex.normSq_apply, pow_two]

private theorem zeroChecks_eval (t x : Axis) (tCut xLo xHi : ℕ)
    (v : Tensor (JetSpline.Data t x)) (ε M R : ℝ) (i : Fin t.width) (j : Fin x.width) :
    ((zeroChecks t x tCut xLo xHi).eval (.cons v (splineTests ε M R))).get .here (pairCoord i j) =
      ε - ((if radialForbidden t tCut i.val then 1 else 0) +
        (if heightForbidden x xLo xHi j.val then 1 else 0)) *
      ‖(JetSpline.coefficients t x (.here : Slot [JetSpline.Data t x] _)).eval
        (.cons v .nil) (pairCoord i j)‖ := by
  let inputs : Tuple Tensor [JetSpline.Data t x, R0, R0, R0] := .cons v (splineTests ε M R)
  let c := (JetSpline.coefficients t x (.here : Slot [JetSpline.Data t x, R0, R0, R0] _)).eval inputs
  change (zeroMargin t x tCut xLo xHi .here (.next (.next .here))).eval
    (.cons c inputs) (pairCoord i j) = _
  exact zeroMargin_eval _ _ _ _ _ _ _ _ ε rfl i j

private theorem node_address (a : Axis) (i : Fin (a.cells+1)) (p : Fin a.depth) :
    (a.address (.inl (i,p))).val < a.nodes ∧ (a.address (.inl (i,p))).val / a.depth = i.val := by
  rw [JetSpline.address_node]
  have upper : i.val*a.depth+p.val < (i.val+1)*a.depth := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left p.isLt _
  exact ⟨upper.trans_le (Nat.mul_le_mul_right _ i.isLt), Nat.div_eq_of_lt_le (Nat.le_add_right _ _) upper⟩

private theorem bubble_address (a : Axis) (i : Fin a.cells) (p : Fin a.bubbles) :
    a.nodes ≤ (a.address (.inr (i,p))).val ∧
      ((a.address (.inr (i,p))).val - a.nodes) / a.bubbles = i.val := by
  rw [JetSpline.address_bubble]
  have upper : i.val*a.bubbles+p.val < (i.val+1)*a.bubbles := by
    rw [Nat.succ_mul]; exact Nat.add_lt_add_left p.isLt _
  refine ⟨by omega, ?_⟩
  rw [show a.nodes+i.val*a.bubbles+p.val-a.nodes = i.val*a.bubbles+p.val by omega]
  exact Nat.div_eq_of_lt_le (Nat.le_add_right _ _) upper

def radialCutoff (cut : ℕ) : JetDof → Prop
  | .node i _ | .bubble i _ => cut ≤ i

def heightCutoff (lo hi : ℕ) : JetDof → Prop
  | .node i _ => i ≤ lo ∨ hi ≤ i
  | .bubble i _ => (i ≤ lo ∨ hi ≤ i) ∧ (i+1 ≤ lo ∨ hi ≤ i+1)

private theorem radial_mask (a : Axis) (cut : ℕ) (d : a.Dof) :
    radialForbidden a cut (a.address d).val = true ↔ radialCutoff cut (a.paperDof d) := by
  rcases d with ⟨i,p⟩ | ⟨i,p⟩
  · obtain ⟨lt,addr⟩ := node_address a i p
    simp [radialForbidden, lt, addr, radialCutoff, Axis.paperDof]
  · obtain ⟨le,addr⟩ := bubble_address a i p
    simp [radialForbidden, not_lt.mpr le, addr, radialCutoff, Axis.paperDof]

private theorem height_mask (a : Axis) (lo hi : ℕ) (d : a.Dof) :
    heightForbidden a lo hi (a.address d).val = true ↔ heightCutoff lo hi (a.paperDof d) := by
  rcases d with ⟨i,p⟩ | ⟨i,p⟩
  · obtain ⟨lt,addr⟩ := node_address a i p
    simp [heightForbidden, lt, addr, outside, heightCutoff, Axis.paperDof]
  · obtain ⟨le,addr⟩ := bubble_address a i p
    simp [heightForbidden, not_lt.mpr le, addr, outside, heightCutoff, Axis.paperDof]

attribute [local irreducible] Region.Mem in
/-- A blocked row or column has zero coefficient. The decoder extends the
coefficient table by zero off its stored degrees of freedom. -/
theorem coefficient_zero (r : SplineLayout P) (v : Tensor (JetSpline.Data r.t r.x)) (M R : ℝ)
    (pass : ∀ ε : ℝ, 0 < ε → (splineChecks r).Mem v (splineTests ε M R))
    (p q : JetDof) (blocked : radialCutoff r.tCut.val p ∨ heightCutoff r.xLo.val r.xHi.val q) :
    (JetSpline.decode r.t r.x v).coef p q = 0 := by
  cases hp : r.t.index p with
  | none => exact JetSpline.decode_unsupported v p q (Or.inl hp)
  | some m =>
    cases hq : r.x.index q with
    | none => exact JetSpline.decode_unsupported v p q (Or.inr hq)
    | some n =>
      obtain ⟨d,rfl⟩ := JetSpline.exists_paperDof r.t p (by simp [hp])
      obtain ⟨e,rfl⟩ := JetSpline.exists_paperDof r.x q (by simp [hq])
      let i := r.t.address d
      let j := r.x.address e
      let z := (JetSpline.decode r.t r.x v).coef (r.t.paperDof d) (r.x.paperDof e)
      by_contra hz
      have test := pass ‖z‖ (norm_pos_iff.mpr hz)
      simp only [splineChecks, Region.inter_mem] at test
      have zeroTest := test.2.2
      unfold Region.Mem at zeroTest
      have positive := zeroTest.1 (pairCoord i j)
      change (0 : ℝ) < ((zeroChecks r.t r.x r.tCut.val r.xLo.val r.xHi.val).eval
        (.cons v (splineTests ‖z‖ M R))).get .here (pairCoord i j) at positive
      rw [zeroChecks_eval, ← JetSpline.decode_coef_eq_table v _ _ i j
        (JetSpline.index_paperDof r.t d) (JetSpline.index_paperDof r.x e)] at positive
      change 0 < ‖z‖ - ((if radialForbidden r.t r.tCut.val i.val then 1 else 0) +
        (if heightForbidden r.x r.xLo.val r.xHi.val j.val then 1 else 0)) * ‖z‖ at positive
      suffices atLeastOne : (1 : ℝ) ≤
          (if radialForbidden r.t r.tCut.val i.val then 1 else 0) +
          (if heightForbidden r.x r.xLo.val r.xHi.val j.val then 1 else 0) by
        have nonpos := mul_le_mul_of_nonneg_right atLeastOne (norm_nonneg z)
        linarith
      rcases blocked with row | col
      · rw [(radial_mask ..).2 row, ite_eq_left rfl]
        split <;> norm_num
      · rw [(height_mask ..).2 col, ite_eq_left rfl]
        split <;> norm_num

end
end AlpogeBuckmaster.Translation.PotentialCyl
