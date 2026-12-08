import Translation.JetBasis
import Translation.JetIndices

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates Breakdown.CertCell.GivenShape Polynomial
noncomputable section

variable {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)

private theorem basis_selected (a : Axis) (k : ℕ) (i : Fin a.cells) (d : a.Dof)
    (cell col : Expr V .int) (lo hi u : Expr V .real)
    (hc : cell.eval env = (i.val : ℤ)) (hd : col.eval env = ((a.address d).val : ℤ)) :
    (basis a k cell col lo hi u).eval env =
      match d with
      | .inl (j,p) =>
        if j = i.castSucc then (nodal a.depth p k u (hi-lo)).eval env
        else if j = i.succ then (nodal a.depth p k (1-u) (-(hi-lo))).eval env else 0
      | .inr (j,s) => if j = i then (bubble a.depth s k (lo+(hi-lo)*u) lo hi).eval env else 0 := by
  classical
  let L (p : ℕ) := (nodal a.depth p k u (hi-lo)).eval env
  let R (p : ℕ) := (nodal a.depth p k (1-u) (-(hi-lo))).eval env
  let B (s : ℕ) := (bubble a.depth s k (lo+(hi-lo)*u) lo hi).eval env
  let g (n : ℤ) : ℝ := ((if (col.eval env : ℤ)-n=0 then 1 else 0 : ℤ) : ℝ)
  have sel (e : a.Dof) : g (a.address e).val = if d=e then 1 else 0 := by
    have eq : (a.address d).val = (a.address e).val ↔ d=e := by
      rw [← Fin.ext_iff, Equiv.apply_eq_iff_eq]
    by_cases h : d=e <;> simp [g, hd, sub_eq_zero, eq, h]
  change (Expr.sumRange _ _).eval env + (Expr.sumRange _ _).eval env = _
  simp only [Expr.eval_sumRange, ← Fin.sum_univ_eq_sum_range]
  change (∑ p : Fin a.depth, (g ((cell.eval env : ℤ)*a.depth+p.val)*L p +
    g (((cell.eval env : ℤ)+1)*a.depth+p.val)*R p)) +
    (∑ s : Fin a.bubbles, g ((a.nodes : ℤ)+(cell.eval env : ℤ)*a.bubbles+s.val)*B s) = _
  rw [hc]
  have leftGate (p : Fin a.depth) :
      g ((i.val : ℤ)*a.depth+p.val) = if d=.inl (i.castSucc,p) then 1 else 0 := by
    simpa only [address_node, Fin.val_castSucc, Nat.cast_add, Nat.cast_mul] using sel (.inl (i.castSucc,p))
  have rightGate (p : Fin a.depth) :
      g (((i.val : ℤ)+1)*a.depth+p.val) = if d=.inl (i.succ,p) then 1 else 0 := by
    simpa only [address_node, Fin.val_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_one] using sel (.inl (i.succ,p))
  have bubbleGate (s : Fin a.bubbles) :
      g ((a.nodes : ℤ)+(i.val : ℤ)*a.bubbles+s.val) = if d=.inr (i,s) then 1 else 0 := by
    simpa only [address_bubble, Nat.cast_add, Nat.cast_mul] using sel (.inr (i,s))
  simp_rw [leftGate,rightGate,bubbleGate]
  rcases d with ⟨j,p⟩ | ⟨j,s⟩
  · have different : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
    by_cases h : j=i.castSucc
    · subst j
      simp [different, ite_mul, L]
    · by_cases hr : j=i.succ
      · subst j
        simp [h, ite_mul, R]
      · simp [h, hr]
  · by_cases h : j=i
    · subst j
      simp [ite_mul,B]
    · simp [h]

/-- A single packed column contributes the physical derivative of precisely
its paper basis polynomial on this cell. Only the cell width must be nonzero. -/
theorem basis_derivative (a : Axis) (k : ℕ) (i : Fin a.cells) (d : a.Dof)
    (A : JetAxis) (depth : A.depth=a.depth) (bubbles : A.bubbleCount=a.bubbles)
    (cell col : Expr V .int) (lo hi u : Expr V .real)
    (hc : cell.eval env = (i.val : ℤ)) (hd : col.eval env = ((a.address d).val : ℤ))
    (hl : A.breaks.getD i.val 0 = lo.eval env)
    (hr : A.breaks.getD (i.val+1) 0 = hi.eval env) (gap : hi.eval env ≠ lo.eval env) :
    (((basis a k cell col lo hi u).eval env : ℝ) : ℂ) =
      (derivative^[k] (A.dofPoly i.val (a.paperDof d))).eval
        (↑((lo.eval env : ℝ) + (hi.eval env-lo.eval env)*u.eval env) : ℂ) := by
  let z := lo+(hi-lo)*u
  have hw : (hi.eval env : ℝ) - lo.eval env ≠ 0 := sub_ne_zero.mpr gap
  have left (p : ℕ) : (nodal a.depth p k u (hi-lo)).eval env =
      (nodal a.depth p k ((z-lo)/(hi-lo)) (hi-lo)).eval env := by
    apply nodal_eval_congr env <;> try rfl
    change _ = ((lo.eval env + (hi.eval env-lo.eval env)*u.eval env) - lo.eval env) /
      (hi.eval env - lo.eval env : ℝ)
    field_simp
    ring
  have right (p : ℕ) : (nodal a.depth p k (1-u) (-(hi-lo))).eval env =
      (nodal a.depth p k ((hi-z)/(hi-lo)) (lo-hi)).eval env := by
    apply nodal_eval_congr env
    · change (1-(u.eval env : ℝ)) = (hi.eval env - (lo.eval env +
        (hi.eval env-lo.eval env)*u.eval env)) / (hi.eval env - lo.eval env : ℝ)
      field_simp
      ring
    · change -((hi.eval env : ℝ) - lo.eval env) = lo.eval env - hi.eval env
      ring
  rw [basis_selected env a k i d cell col lo hi u hc hd]
  rcases d with ⟨j,p⟩ | ⟨j,s⟩
  · simp only [Axis.paperDof, JetAxis.dofPoly, depth, p.isLt, ↓reduceIte, hl, hr]
    by_cases h : j = i.castSucc
    · subst j
      simp only [Fin.val_castSucc, ↓reduceIte, left]
      exact
        (nodalLeft_derivative env a.depth p k z lo hi)
    · have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
      by_cases h' : j = i.succ
      · subst j
        simp [h, Fin.val_succ, right]
        simpa only [show (z.eval env : ℝ) = lo.eval env + (hi.eval env-lo.eval env)*u.eval env from rfl,
          Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub] using
          nodalRight_derivative env a.depth p k z lo hi
      · have hn' : j.val ≠ i.val+1 := fun e => h' (Fin.ext e)
        simp [h,hn,h',hn']
  · simp only [Axis.paperDof, JetAxis.dofPoly, bubbles, s.isLt, and_true, depth, hl, hr]
    by_cases h : j=i
    · subst j
      simp only [↓reduceIte]
      exact bubble_derivative env a.depth s k z lo hi
    · have hn : j.val ≠ i.val := fun e => h (Fin.ext e)
      simp [h,hn]

end
end AlpogeBuckmaster.Translation.JetSpline
