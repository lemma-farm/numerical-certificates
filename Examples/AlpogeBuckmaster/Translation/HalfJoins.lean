import Auxiliary.HalfJoinResiduals
import Auxiliary.SplineMesh

namespace AlpogeBuckmaster.Translation.Splines
open NumericalCertificates RealNode PlaneJoins MvPolynomial
open Breakdown.CellCert.GivenFields (atFirst atSecond tDeriv xDeriv cellCount)
open Breakdown.CertCell.Instance (SplineJoins)
noncomputable section

/-- The two interior checks in `joins` at each order through `a`. -/
def HalfPass (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (a : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ o ≤ a,
    let out := (joins nt nx dt dx o false).eval (.cons c (.cons t (.cons x (.cons (fun _ => ε) .nil))))
    (∀ u, 0 < out.get .here u) ∧ (∀ u, 0 < out.get (.next .here) u)

private theorem tMargin (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin (nt-1)) (j : Fin nx) (q : Fin (dx+1))
    (o : ℕ) (ε : ℝ) :
    ((joins nt nx dt dx o false).eval (.cons c (.cons t (.cons x (.cons (fun _ => ε) .nil))))).get
        .here (traceCoord i j q) =
      ε - ‖(tTrace c (leftCell i) j q o (t (vecCoord (joinKnot i))) -
        tTrace c (rightCell i) j q o (t (vecCoord (joinKnot i))))‖ := by
  let d := (tDifference (.here : Slot [Coeffs nt nx dt dx, Vec (nt+1)] _)
    (.next .here) o).eval (.cons c (.cons t .nil))
  change (joinMargin (.here : Slot [⟨.complex,[nt-1,nx,dx+1]⟩, R0] _) (.next .here)).eval
    (.cons d (.cons (fun _ => ε) .nil)) (traceCoord i j q) = _
  rw [joinMargin_eval _ _ _ ε rfl]
  change ε - ‖d (traceCoord i j q)‖ = _
  simp only [d, tDifference_eval, Tuple.get]

private theorem xMargin (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin (nx-1)) (p : Fin (dt+1))
    (o : ℕ) (ε : ℝ) :
    ((joins nt nx dt dx o false).eval (.cons c (.cons t (.cons x (.cons (fun _ => ε) .nil))))).get
        (.next .here) (traceCoord i j p) =
      ε - ‖(xTrace c i (leftCell j) p o (x (vecCoord (joinKnot j))) -
        xTrace c i (rightCell j) p o (x (vecCoord (joinKnot j))))‖ := by
  let d := (xDifference (.here : Slot [Coeffs nt nx dt dx, Vec (nx+1)] _)
    (.next .here) o).eval (.cons c (.cons x .nil))
  change (joinMargin (.here : Slot [⟨.complex,[nt,nx-1,dt+1]⟩, R0] _) (.next .here)).eval
    (.cons d (.cons (fun _ => ε) .nil)) (traceCoord i j p) = _
  rw [joinMargin_eval _ _ _ ε rfl]
  change ε - ‖d (traceCoord i j p)‖ = _
  simp only [d, xDifference_eval, Tuple.get]

private theorem tTrace_eq (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (pass : HalfPass t x c a)
    (i : Fin (nt-1)) (j : Fin nx) (q : Fin (dx+1)) (o : ℕ) (ho : o ≤ a) :
    let k := t (vecCoord (joinKnot i))
    tTrace c (leftCell i) j q o k = tTrace c (rightCell i) j q o k := by
  intro k
  apply sub_eq_zero.mp
  by_contra h
  have hp := (pass _ (norm_pos_iff.mpr h) o ho).1 (traceCoord i j q)
  dsimp only at hp
  rw [tMargin] at hp
  simp [k] at hp

private theorem xTrace_eq (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (pass : HalfPass t x c a)
    (i : Fin nt) (j : Fin (nx-1)) (p : Fin (dt+1)) (o : ℕ) (ho : o ≤ a) :
    let k := x (vecCoord (joinKnot j))
    xTrace c i (leftCell j) p o k = xTrace c i (rightCell j) p o k := by
  intro k
  apply sub_eq_zero.mp
  by_contra h
  have hp := (pass _ (norm_pos_iff.mpr h) o ho).2 (traceCoord i j p)
  dsimp only at hp
  rw [xMargin] at hp
  simp [k] at hp

private theorem trace_monomial {k l : Fin 2} (hk : k ≠ l) (c : ℂ) (p q o : ℕ) (r : ℝ) :
    bind₁ (fun j => if j = l then C (r : ℂ) else X k)
      ((pderiv l)^[o] (C c * X k ^ p * X l ^ q)) =
    C (c * (jetValue o q r : ℂ)) * X k ^ p := by
  rw [monomial_derivative hk]
  simp only [map_mul, map_pow, bind₁_C_right, bind₁_X_right, hk, ite_false, ite_true,
    jetValue, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  rw [← C_pow]
  ring

theorem piece_tTrace (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (o : ℕ) (r : ℝ) :
    atFirst (r : ℂ) (tDeriv o ((decodeHalf t x c).piece i.val j.val)) =
      ∑ q : Fin (dx+1), C (tTrace c i j q o r) * X 1 ^ q.val := by
  let D : Module.End ℂ (MvPolynomial (Fin 2) ℂ) := (pderiv 0).toLinearMap
  simp only [decodeHalf, i.isLt, j.isLt, ↓reduceDIte]
  change atFirst (r : ℂ) (D^[o] (∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
    C (c (coeffCoord i j p q)) * X 0 ^ p.val * X 1 ^ q.val)) = _
  rw [Finset.sum_comm]
  simp only [← pow_apply_eq_iterate, map_sum, atFirst]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [tTrace, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pow_apply_eq_iterate, mul_right_comm (C (c (coeffCoord i j p q)))]
  exact trace_monomial (by decide : (1 : Fin 2) ≠ 0) _ _ _ _ _

theorem piece_xTrace (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (i : Fin nt) (j : Fin nx) (o : ℕ) (r : ℝ) :
    atSecond (r : ℂ) (xDeriv o ((decodeHalf t x c).piece i.val j.val)) =
      ∑ p : Fin (dt+1), C (xTrace c i j p o r) * X 0 ^ p.val := by
  let D : Module.End ℂ (MvPolynomial (Fin 2) ℂ) := (pderiv 1).toLinearMap
  simp only [decodeHalf, i.isLt, j.isLt, ↓reduceDIte]
  change atSecond (r : ℂ) (D^[o] (∑ p : Fin (dt+1), ∑ q : Fin (dx+1),
    C (c (coeffCoord i j p q)) * X 0 ^ p.val * X 1 ^ q.val)) = _
  simp only [← pow_apply_eq_iterate, map_sum, atSecond]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [xTrace, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pow_apply_eq_iterate]
  exact trace_monomial (by decide : (0 : Fin 2) ≠ 1) _ _ _ _ _

/-- The decoded half satisfies the paper's mesh and interior spline joins. -/
theorem splineJoins (t : Tensor (Vec (nt+1))) (x : Tensor (Vec (nx+1)))
    (c : Tensor (Coeffs nt nx dt dx)) (ht : MeshPass t) (hx : MeshPass x)
    (pass : HalfPass t x c a) : SplineJoins a (decodeHalf t x c) := by
  have countT : cellCount (decodeHalf t x c).mesh.tBreaks = nt := cellCount_ofFn t
  have countX : cellCount (decodeHalf t x c).mesh.xBreaks = nx := cellCount_ofFn x
  refine ⟨mesh_valid t x c ht hx, ?_, ?_⟩
  · intro i hi hi' j hj o ho
    rw [countT] at hi'
    let I : Fin (nt-1) := ⟨i-1, by omega⟩
    let J : Fin nx := ⟨j, countX ▸ hj⟩
    have hir : (rightCell I).val = i := by change i-1+1=i; omega
    have knot : (decodeHalf t x c).mesh.tBreaks.getD i 0 = t (vecCoord (joinKnot I)) := by
      rw [← hir]
      exact knot_getD t (joinKnot I) 0
    rw [knot, ← hir]
    change atFirst _ (tDeriv o ((decodeHalf t x c).piece (leftCell I).val J.val)) =
      atFirst _ (tDeriv o ((decodeHalf t x c).piece (rightCell I).val J.val))
    rw [piece_tTrace, piece_tTrace]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [tTrace_eq t x c pass I J q o ho]
  · intro j hj hj' i hi o ho
    rw [countX] at hj'
    let J : Fin (nx-1) := ⟨j-1, by omega⟩
    let I : Fin nt := ⟨i, countT ▸ hi⟩
    have hjr : (rightCell J).val = j := by change j-1+1=j; omega
    have knot : (decodeHalf t x c).mesh.xBreaks.getD j 0 = x (vecCoord (joinKnot J)) := by
      rw [← hjr]
      exact knot_getD x (joinKnot J) 0
    rw [knot, ← hjr]
    change atSecond _ (xDeriv o ((decodeHalf t x c).piece I.val (leftCell J).val)) =
      atSecond _ (xDeriv o ((decodeHalf t x c).piece I.val (rightCell J).val))
    rw [piece_xTrace, piece_xTrace]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [xTrace_eq t x c pass I J p o ho]

end
end AlpogeBuckmaster.Translation.Splines
