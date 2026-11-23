import Certificate.PlaneJoins
import NumericalCertificates.Auxiliary
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.PlaneJoins
open NumericalCertificates Splines RealNode
open Breakdown.CellCert.GivenFields (Spline atSecond xDeriv cellCount)
open Breakdown.CertCell.Instance (ChartScalar SplineJoins IsJoinedScalar)
open MvPolynomial
noncomputable section

def consCoord (i : Fin n) (u : Coord s) : Coord (n :: s) := Fin.cases i u

def coeffCoord (i : Fin nt) (j : Fin nx) (p : Fin (dt+1)) (q : Fin (dx+1)) :
    Coord [nt, nx, dt+1, dx+1] := consCoord i (consCoord j (pairCoord p q))

def planeCoord (i : Fin nt) (p : Fin (dt+1)) (o : Fin (a+1)) :
    Coord [nt, dt+1, a+1] := consCoord i (pairCoord p o)

private def coordHeadTail (n : ℕ) (s : Shape) : Fin n × Coord s ≃ Coord (n :: s) where
  toFun u := consCoord u.1 u.2
  invFun u := (u 0, fun i => u i.succ)
  left_inv _ := rfl
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

theorem sum_coord_cons {M : Type} [AddCommMonoid M] (f : Coord (n :: s) → M) :
    ∑ u, f u = ∑ i : Fin n, ∑ v : Coord s, f (consCoord i v) :=
  ((coordHeadTail n s).sum_comp f).symm.trans (Fintype.sum_prod_type _)

theorem sum_coeffs (f : Coord [nt,nx,dt+1,dx+1] → ℂ) :
    ∑ u, f u = ∑ i, ∑ j, ∑ p, ∑ q, f (coeffCoord i j p q) := by
  rw [sum_coord_cons]
  simp_rw [sum_coord_cons (s := [dt+1, dx+1]), sumMatrix]
  rfl

private theorem sum_plane {M : Type} [AddCommMonoid M] (f : Coord [nt,dt+1,a+1] → M) :
    ∑ u, f u = ∑ i, ∑ p, ∑ o, f (planeCoord i p o) := by
  rw [sum_coord_cons]
  simp_rw [sumMatrix]
  rfl

/-- Zero extension applies to cells outside the supplied mesh. The same
coefficient table is suitable for the within-half checks in `Splines`. -/
def decodeHalf (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) : Spline where
  mesh := ⟨List.ofFn (t ∘ vecCoord), List.ofFn (x ∘ vecCoord)⟩
  piece i j := if hi : i < nt then if hj : j < nx then
    ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      C (c (coeffCoord ⟨i, hi⟩ ⟨j, hj⟩ p q)) * X 0 ^ p.val * X 1 ^ q.val
    else 0 else 0

/-- Both halves decode the radial knot vector from the same input. -/
def decode (decay : ℕ) (t : Tensor (Vec (nt+1)))
    (xu : Tensor (Vec (nu+1))) (xl : Tensor (Vec (nl+1)))
    (upper : Tensor (Coeffs nt nu dt du)) (lower : Tensor (Coeffs nt nl dt dl)) :
    ChartScalar := ⟨decodeHalf t xu upper, decodeHalf t xl lower, decay⟩

def gate {k : Kind} (i j : ℕ) : Scalar k :=
  match k with
  | .int => if (i : ℤ) - j = 0 then 1 else 0
  | .real => ((if (i : ℤ) - j = 0 then 1 else 0 : ℤ) : ℝ)
  | .complex => (((if (i : ℤ) - j = 0 then 1 else 0 : ℤ) : ℝ) : ℂ)

theorem gate_complex (i j : ℕ) : gate (k := .complex) i j = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gate, sub_eq_zero, h]

theorem gate_real_fin (i j : Fin n) : gate (k := .real) i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [gate]
  · have hval : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [gate, sub_eq_zero, h, hval]

private theorem planeCoord_cell (i : Fin nt) (p : Fin (dt+1)) (o : Fin (a+1)) :
    planeCoord i p o 0 = i := rfl

private theorem planeCoord_degree (i : Fin nt) (p : Fin (dt+1)) (o : Fin (a+1)) :
    planeCoord i p o 1 = p := rfl

private theorem planeCoord_order (i : Fin nt) (p : Fin (dt+1)) (o : Fin (a+1)) :
    planeCoord i p o 2 = o := rfl

/-- Read a normalized trace coefficient with zero extension in the
transverse degree, including an empty transverse cell table. -/
def planeCoefficient (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (p : Fin (dt+1)) (o : ℕ) : ℂ :=
  ∑ j : Fin nx, ∑ q : Fin (dx+1), if j.val = 0 ∧ q.val = o then c (coeffCoord i j p q) else 0

private theorem traceTable_eval (c : Slot Γ (Coeffs nt nx dt dx)) (env : Tuple Tensor Γ)
    (i : Fin nt) (p : Fin (dt+1)) (o : Fin (a+1)) :
    (traceTable c a).eval env (planeCoord i p o) = planeCoefficient (env.get c) i p o.val := by
  change (∑ u : Coord [nt,nx,dt+1,dx+1], env.get c u * gate (k := .complex) (u 1).val 0 *
    gate (k := .complex) (u 3).val o.val * gate (k := .complex) i.val (u 0).val *
    gate (k := .complex) p.val (u 2).val) = _
  rw [sum_coeffs]
  change (∑ b : Fin nt, ∑ j : Fin nx, ∑ r : Fin (dt+1), ∑ q : Fin (dx+1),
    env.get c (coeffCoord b j r q) * gate (k := .complex) j.val 0 * gate (k := .complex) q.val o.val *
      gate (k := .complex) i.val b.val * gate (k := .complex) p.val r.val) = _
  simp only [gate_complex, ← Fin.ext_iff (a := i), ← Fin.ext_iff (a := p), mul_ite,
    mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  unfold planeCoefficient
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val = 0 <;> simp [hj]

private theorem plane_margin (upper : Tensor (Coeffs nt nu dt du)) (lower : Tensor (Coeffs nt nl dt dl))
    (ε : ℝ) (i : Fin nt) (p : Fin (dt+1)) (o : Fin (a+1)) :
    ((residuals nt nu nl dt du dl a).eval (.cons upper (.cons lower (.cons (fun _ => ε) .nil)))).get
      .here (planeCoord i p o) =
    ε - ‖planeCoefficient upper i p o.val - (-1 : ℂ)^o.val * planeCoefficient lower i p o.val‖ := by
  let u := (traceTable (.here : Slot [Coeffs nt nu dt du] _) a).eval (.cons upper .nil)
  let l := (traceTable (.here : Slot [Coeffs nt nl dt dl] _) a).eval (.cons lower .nil)
  let z (U L : Coord [nt,dt+1,a+1]) : ℂ :=
    u U - (-(((1 : ℤ) : ℝ) : ℂ))^((o.val : ℤ).toNat) * l L
  change (∑ U : Coord [nt,dt+1,a+1], ∑ L : Coord [nt,dt+1,a+1], ∑ _ : Coord [],
    (ε - Real.sqrt ((z U L).re^2 + (z U L).im^2)) *
      gate (k := .real) i.val (U 0).val * gate (k := .real) p.val (U 1).val *
      gate (k := .real) o.val (U 2).val * gate (k := .real) i.val (L 0).val *
      gate (k := .real) p.val (L 1).val * gate (k := .real) o.val (L 2).val) = _
  simp_rw [sum_plane]
  simp [planeCoord_cell, planeCoord_degree, planeCoord_order, gate_real_fin, mul_ite,
    Finset.sum_ite_irrel, Coord, Complex.norm_def, Complex.normSq_apply, sq,
    z, u, l, traceTable_eval, Tuple.get]

theorem monomial_derivative {k l : Fin 2} (h : k ≠ l) (c : ℂ) (p q o : ℕ) :
    (pderiv l)^[o] (C c * X k ^ p * X l ^ q) =
      C (c * (q.descFactorial o : ℂ)) * X k ^ p * X l ^ (q-o) := by
  induction o with
  | zero => simp
  | succ o ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_mul, pderiv_C_mul, pderiv_pow, pderiv_pow,
      pderiv_X_of_ne h, pderiv_X_self, mul_zero, mul_zero, zero_mul, zero_add, mul_one,
      Nat.descFactorial_succ, Nat.cast_mul, Nat.sub_sub, ← C_eq_natCast]
    simp only [C_mul]
    ring

private theorem monomial_trace (c : ℂ) (p q o : ℕ) :
    atSecond 0 (xDeriv o (C c * X 0 ^ p * X 1 ^ q)) =
      C ((o.factorial : ℂ) * (if q = o then c else 0)) * X 0 ^ p := by
  rw [xDeriv, monomial_derivative (by decide : (0 : Fin 2) ≠ 1)]
  simp only [atSecond, map_mul, map_pow, bind₁_C_right, bind₁_X_right,
    show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true, C_0]
  rcases lt_trichotomy q o with h | rfl | h
  · simp [Nat.descFactorial_eq_zero_iff_lt.mpr h, h.ne]
  · simp [Nat.descFactorial_self, mul_comm]
  · simp [Nat.sub_ne_zero_of_lt h, h.ne']

private theorem piece_trace (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (o : ℕ) :
    atSecond 0 (xDeriv o ((decodeHalf t x c).piece i.val 0)) =
      ∑ p : Fin (dt+1), C ((o.factorial : ℂ) * planeCoefficient c i p o) * X 0 ^ p.val := by
  by_cases hx : 0 < nx
  · let j : Fin nx := ⟨0, hx⟩
    have hc (p : Fin (dt+1)) : planeCoefficient c i p o =
        ∑ q : Fin (dx+1), if q.val = o then c (coeffCoord i j p q) else 0 := by
      unfold planeCoefficient
      have atZero (k : Fin nx) : k.val = 0 ↔ k = j := by rw [Fin.ext_iff]
      simp [atZero, ite_and, Finset.sum_ite_irrel]
    let D : Module.End ℂ (MvPolynomial (Fin 2) ℂ) := (pderiv 1).toLinearMap
    change atSecond 0 (xDeriv o (if hi : i.val < nt then if hj : 0 < nx then
      ∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
        C (c (coeffCoord ⟨i.val, hi⟩ ⟨0, hj⟩ p q)) * X 0 ^ p.val * X 1 ^ q.val
      else 0 else 0)) = _
    simp only [i.isLt, hx, ↓reduceDIte]
    change atSecond 0 (D^[o] (∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
      C (c (coeffCoord i j p q)) * X 0 ^ p.val * X 1 ^ q.val)) = _
    simp only [← pow_apply_eq_iterate, map_sum]
    unfold atSecond
    rw [map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_sum, hc, Finset.mul_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pow_apply_eq_iterate]
    exact monomial_trace _ _ _ _
  · have hz : nx = 0 := Nat.eq_zero_of_not_pos hx
    subst nx
    let D : Module.End ℂ (MvPolynomial (Fin 2) ℂ) := (pderiv 1).toLinearMap
    have hzero : xDeriv o 0 = 0 := (pow_apply_eq_iterate D o 0).symm.trans (map_zero (D^o))
    simp [decodeHalf, planeCoefficient, hzero, atSecond]

/-- The full polynomial matching condition on the plane follows from the
finite residuals, with the correct sign at each derivative order. -/
theorem plane_joins (decay : ℕ) (t : Tensor (Vec (nt+1)))
    (xu : Tensor (Vec (nu+1))) (xl : Tensor (Vec (nl+1)))
    (upper : Tensor (Coeffs nt nu dt du)) (lower : Tensor (Coeffs nt nl dt dl))
    (pass : ∀ ε : ℝ, 0 < ε → ∀ u,
      0 < ((residuals nt nu nl dt du dl a).eval (.cons upper (.cons lower (.cons (fun _ => ε) .nil)))).get
        .here u) :
    let S := decode decay t xu xl upper lower
    ∀ i < cellCount S.upper.mesh.tBreaks, ∀ o ≤ a,
      atSecond 0 (xDeriv o (S.upper.piece i 0)) =
        C ((-1 : ℂ)^o) * atSecond 0 (xDeriv o (S.lower.piece i 0)) := by
  intro S i hi o ho
  have count : cellCount S.upper.mesh.tBreaks = nt := by
    change (List.ofFn (t ∘ vecCoord)).length - 1 = nt
    simp
  let I : Fin nt := ⟨i, count ▸ hi⟩
  let O : Fin (a+1) := ⟨o, Nat.lt_succ_of_le ho⟩
  have matchCoeff (p : Fin (dt+1)) :
      planeCoefficient upper I p o = (-1 : ℂ)^o * planeCoefficient lower I p o := by
    apply sub_eq_zero.mp
    by_contra h
    have hp := pass _ (norm_pos_iff.mpr h) (planeCoord I p O)
    rw [plane_margin] at hp
    simp [O] at hp
  change atSecond 0 (xDeriv o ((decodeHalf t xu upper).piece I.val 0)) =
    C ((-1 : ℂ)^o) * atSecond 0 (xDeriv o ((decodeHalf t xl lower).piece I.val 0))
  rw [piece_trace, piece_trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [matchCoeff, ← mul_assoc, ← C_mul]
  congr 2
  ring

/-- Assemble the paper's joined scalar from the within-half joins on the
decoded splines and the across-plane residuals on their coefficient tables. -/
theorem isJoinedScalar (decay : ℕ) (t : Tensor (Vec (nt+1)))
    (xu : Tensor (Vec (nu+1))) (xl : Tensor (Vec (nl+1)))
    (upper : Tensor (Coeffs nt nu dt du)) (lower : Tensor (Coeffs nt nl dt dl))
    (hu : SplineJoins a (decodeHalf t xu upper)) (hl : SplineJoins a (decodeHalf t xl lower))
    (pass : ∀ ε : ℝ, 0 < ε → ∀ u,
      0 < ((residuals nt nu nl dt du dl a).eval (.cons upper (.cons lower (.cons (fun _ => ε) .nil)))).get
        .here u) :
    IsJoinedScalar a (decode decay t xu xl upper lower) :=
  ⟨hu, hl, rfl, plane_joins decay t xu xl upper lower pass⟩

end
end AlpogeBuckmaster.Translation.PlaneJoins
