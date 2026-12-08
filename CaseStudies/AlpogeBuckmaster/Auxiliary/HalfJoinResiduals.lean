import Translation.PlaneJoins

namespace AlpogeBuckmaster.Translation.Splines
open NumericalCertificates RealNode PlaneJoins
noncomputable section

def traceCoord (i : Fin m) (j : Fin n) (p : Fin d) : Coord [m,n,d] :=
  consCoord i (pairCoord j p)

def leftCell (i : Fin (n-1)) : Fin n := ⟨i.val, by have := i.isLt; omega⟩

def rightCell (i : Fin (n-1)) : Fin n := ⟨i.val+1, by have := i.isLt; omega⟩

def joinKnot (i : Fin (n-1)) : Fin (n+1) := (rightCell i).castSucc

def jetValue (o p : ℕ) (x : ℝ) : ℝ := (p.descFactorial o : ℝ) * x^(p-o)

private theorem falling_eval (env : ∀ {k}, V k → Scalar k) (p : Expr V .int) (m o : ℕ)
    (hp : p.eval env = (m : ℤ)) : (falling p o).eval env = (m.descFactorial o : ℤ) := by
  induction o with
  | zero => rfl
  | succ o ih =>
    change (falling p o).eval env * (p.eval env - (o : ℤ)) = _
    rw [hp, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : o ≤ m
    · rw [Nat.cast_sub h, mul_comm]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]

private theorem derivativeAt_eval (env : ∀ {k}, V k → Scalar k) (p : Expr V .int)
    (x : Expr V .real) (m o : ℕ) (hp : p.eval env = (m : ℤ)) :
    (derivativeAt p o x).eval env = jetValue o m (x.eval env) := by
  change ((falling p o).eval env : ℝ) * (x.eval env)^((p.eval env - (o : ℤ)).toNat) = _
  rw [hp, falling_eval env p m o hp]
  simp [jetValue]

def tTrace (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (q : Fin (dx+1))
    (o : ℕ) (t : ℝ) : ℂ :=
  ∑ p : Fin (dt+1), c (coeffCoord i j p q) * (jetValue o p.val t : ℂ)

def xTrace (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (p : Fin (dt+1))
    (o : ℕ) (x : ℝ) : ℂ :=
  ∑ q : Fin (dx+1), c (coeffCoord i j p q) * (jetValue o q.val x : ℂ)

theorem tDifference_eval (c : Slot Γ (Coeffs nt nx dt dx)) (t : Slot Γ (Vec (nt+1)))
    (env : Tuple Tensor Γ) (i : Fin (nt-1)) (j : Fin nx) (q : Fin (dx+1)) (o : ℕ) :
    let k := env.get t (vecCoord (joinKnot i))
    (tDifference c t o).eval env (traceCoord i j q) =
      tTrace (env.get c) (leftCell i) j q o k - tTrace (env.get c) (rightCell i) j q o k := by
  intro k
  let term (u : Coord [nt,nx,dt+1,dx+1]) (v : Coord [nt+1]) : ℂ :=
    env.get c u * (((gate (k := .real) (u 0).val (leftCell i).val -
      gate (k := .real) (u 0).val (rightCell i).val) *
      gate (k := .real) (v 0).val (joinKnot i).val *
      jetValue o (u 2).val (env.get t v) : ℝ) : ℂ) *
    gate (k := .complex) j.val (u 1).val * gate (k := .complex) q.val (u 3).val
  trans ∑ u, ∑ v, term u v
  · change (∑ u : Coord [nt,nx,dt+1,dx+1], ∑ v : Coord [nt+1], _) = _
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    let g (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)
    change env.get c u * (((g (u 0).val i.val - g (u 0).val ((i.val : ℤ)+1)) *
      g (v 0).val ((i.val : ℤ)+1) * (derivativeAt _ o _).eval _ : ℝ) : ℂ) *
      gate (k := .complex) j.val (u 1).val * gate (k := .complex) q.val (u 3).val = _
    rw [derivativeAt_eval _ _ _ (u 2).val _ rfl]
    simp only [term, g, leftCell, rightCell, joinKnot, Fin.val_castSucc]
    rfl
  · simp_rw [sum_coeffs, sumVector]
    change (∑ l : Fin nt, ∑ h : Fin nx, ∑ p : Fin (dt+1), ∑ r : Fin (dx+1), ∑ b : Fin (nt+1),
      env.get c (coeffCoord l h p r) * (((gate (k := .real) l.val (leftCell i).val -
        gate (k := .real) l.val (rightCell i).val) * gate (k := .real) b.val (joinKnot i).val *
        jetValue o p.val (env.get t (vecCoord b)) : ℝ) : ℂ) *
        gate (k := .complex) j.val h.val * gate (k := .complex) q.val r.val) = _
    simp [gate_real_fin, gate_complex, ← Fin.ext_iff (a := j), ← Fin.ext_iff (a := q),
      apply_ite (fun r : ℝ => (r : ℂ)),
      sub_mul, mul_sub, mul_ite, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_irrel, tTrace, k]

theorem xDifference_eval (c : Slot Γ (Coeffs nt nx dt dx)) (x : Slot Γ (Vec (nx+1)))
    (env : Tuple Tensor Γ) (i : Fin nt) (j : Fin (nx-1)) (p : Fin (dt+1)) (o : ℕ) :
    let k := env.get x (vecCoord (joinKnot j))
    (xDifference c x o).eval env (traceCoord i j p) =
      xTrace (env.get c) i (leftCell j) p o k - xTrace (env.get c) i (rightCell j) p o k := by
  intro k
  let term (u : Coord [nt,nx,dt+1,dx+1]) (v : Coord [nx+1]) : ℂ :=
    env.get c u * (((gate (k := .real) (u 1).val (leftCell j).val -
      gate (k := .real) (u 1).val (rightCell j).val) *
      gate (k := .real) (v 0).val (joinKnot j).val *
      jetValue o (u 3).val (env.get x v) : ℝ) : ℂ) *
    gate (k := .complex) i.val (u 0).val * gate (k := .complex) p.val (u 2).val
  trans ∑ u, ∑ v, term u v
  · change (∑ u : Coord [nt,nx,dt+1,dx+1], ∑ v : Coord [nx+1], _) = _
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    let g (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)
    change env.get c u * (((g (u 1).val j.val - g (u 1).val ((j.val : ℤ)+1)) *
      g (v 0).val ((j.val : ℤ)+1) * (derivativeAt _ o _).eval _ : ℝ) : ℂ) *
      gate (k := .complex) i.val (u 0).val * gate (k := .complex) p.val (u 2).val = _
    rw [derivativeAt_eval _ _ _ (u 3).val _ rfl]
    simp only [term, g, leftCell, rightCell, joinKnot, Fin.val_castSucc]
    rfl
  · simp_rw [sum_coeffs, sumVector]
    change (∑ h : Fin nt, ∑ l : Fin nx, ∑ r : Fin (dt+1), ∑ q : Fin (dx+1), ∑ b : Fin (nx+1),
      env.get c (coeffCoord h l r q) * (((gate (k := .real) l.val (leftCell j).val -
        gate (k := .real) l.val (rightCell j).val) * gate (k := .real) b.val (joinKnot j).val *
        jetValue o q.val (env.get x (vecCoord b)) : ℝ) : ℂ) *
        gate (k := .complex) i.val h.val * gate (k := .complex) p.val r.val) = _
    simp [gate_real_fin, gate_complex, ← Fin.ext_iff (a := i), ← Fin.ext_iff (a := p),
      apply_ite (fun r : ℝ => (r : ℂ)),
      sub_mul, mul_sub, mul_ite, ite_mul, Finset.sum_sub_distrib, Finset.sum_ite_irrel, xTrace, k]

theorem joinMargin_eval (d : Slot Γ ⟨.complex,[m,n,l]⟩) (e : Slot Γ R0) (env : Tuple Tensor Γ)
    (ε : ℝ) (he : env.get e = fun _ => ε) (i : Fin m) (j : Fin n) (p : Fin l) :
    (joinMargin d e).eval env (traceCoord i j p) = ε - ‖env.get d (traceCoord i j p)‖ := by
  let u := env.get d
  change (∑ k : Coord [m,n,l], ∑ z : Coord [],
    (env.get e z - Real.sqrt ((u k).re^2 + (u k).im^2)) * gate (k := .real) i.val (k 0).val *
      gate (k := .real) j.val (k 1).val * gate (k := .real) p.val (k 2).val) = _
  rw [he, sum_coord_cons]
  simp_rw [sumMatrix]
  change (∑ a : Fin m, ∑ b : Fin n, ∑ c : Fin l, ∑ _ : Coord [],
    (ε - Real.sqrt ((u (traceCoord a b c)).re^2 + (u (traceCoord a b c)).im^2)) *
      gate (k := .real) i.val a.val * gate (k := .real) j.val b.val * gate (k := .real) p.val c.val) = _
  simp [gate_real_fin, mul_ite, Finset.sum_ite_irrel, Coord, Complex.norm_def, Complex.normSq_apply, sq, u]

end
end AlpogeBuckmaster.Translation.Splines
