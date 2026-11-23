import Certificate.ReducedKeyJet
import Auxiliary.HalfJoinResiduals
import Translation.ReducedJetSources
import Translation.AxisKeyOrigin

namespace AlpogeBuckmaster.Translation.ReducedJet
open NumericalCertificates RealNode Breakdown.CertCell.GivenShape Polynomial
open ProfileKey (C0 Layout AxisData)
open private axisOffset from Certificate.ProfileKey
open private originPolynomial scalar_sum from Translation.AxisKeyOrigin
open private originTerm originInputs originPolynomialJet originConstantJet from Certificate.ReducedKeyJet
open private scalar add_eval from Translation.ReducedJet
open private derivativeAt_eval from Auxiliary.HalfJoinResiduals
open private lookup from NumericalCertificates.Real
noncomputable section

private theorem originTerm_eval {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)
    (j : Expr V .int) (k p m : ℕ) (t e : Expr V .real) (hj : j.eval env = (m : ℤ)) :
    (originTerm j k p t e).eval env =
      (derivative^[k] ((X^m : Polynomial ℝ)*(X-C (e.eval env))^p)).eval (t.eval env) := by
  rw [originTerm, Expr.eval_sumRange, iterate_derivative_mul, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (((↑(k.choose i) * ↑(p.descFactorial i) : ℤ) : ℝ) * (t.eval env - e.eval env)^(p-i) *
    (Splines.derivativeAt j (k-i) t).eval env) = _
  rw [derivativeAt_eval env j t m (k-i) hj, iterate_derivative_X_pow_eq_C_mul, iterate_derivative_X_sub_pow]
  simp only [Splines.jetValue, Int.cast_mul, Int.cast_natCast, eval_natCast, eval_mul, eval_C,
    eval_pow, eval_X, eval_sub, nsmul_eq_mul]
  ring

private def shiftedPolynomial (d : ℕ) (c : Tensor (Vec (d+1))) : Polynomial ℝ :=
  ∑ i : Fin (d+1), monomial i.val (c (vecCoord i))

private theorem shiftedPolynomial_eval_zero (d : ℕ) (c : Tensor (Vec (d+1))) :
    (shiftedPolynomial d c).eval 0 = c (vecCoord (0 : Fin (d+1))) := by
  simp only [shiftedPolynomial, eval_finsetSum, eval_monomial]
  rw [Finset.sum_eq_single (0 : Fin (d+1))]
  · simp
  · intro i _ hi
    rw [zero_pow (fun h => hi (Fin.ext h)), mul_zero]
  · simp

private theorem polynomialJet_sum (d : ℕ) (c : Tensor (Vec (d+1))) (k p : ℕ) (t e : ℝ) :
    (∑ i : Fin (d+1), c (vecCoord i) * (derivative^[k] ((X^i.val : Polynomial ℝ)*(X-C e)^p)).eval t) =
      (derivative^[k] ((X-C e)^p * shiftedPolynomial d c)).eval t := by
  rw [shiftedPolynomial, Finset.mul_sum, iterate_derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← C_mul_X_pow_eq_monomial]
  rw [show (X-C e)^p * (C (c (vecCoord i))*X^i.val) =
    C (c (vecCoord i))*(X^i.val*(X-C e)^p) by ring]
  rw [iterate_derivative_C_mul, eval_mul, eval_C]

private theorem derivative_add_const (p : Polynomial ℝ) (c t : ℝ) (k : ℕ) :
    (derivative^[k] (C c+p)).eval t =
      (if k=0 then c else 0) + (derivative^[k] p).eval t := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_add, derivative_C, zero_add]
    simp

private def branchWeight (t e : ℝ) : ℝ := 1 - if 0 < t-e then 1 else 0

private theorem branchWeight_eval {V : Kind → Type} (f : ∀ {k}, V k → Scalar k) (T E : Expr V .real)
    (t e : ℝ) (hT : T.eval f = t) (hE : E.eval f = e) (apart : t ≠ e) :
    (1-JetSpline.positiveSide (T-E)).eval f = branchWeight t e := by
  have miss : (T-E).eval f ≠ 0 := by
    change T.eval f - E.eval f ≠ 0
    rwa [hT,hE,sub_ne_zero]
  have h := JetSpline.positiveSide_eval f (T-E) miss
  change (JetSpline.positiveSide (T-E)).eval f = if 0 < T.eval f-E.eval f then 1 else 0 at h
  change ((1 : ℤ) : ℝ) - (JetSpline.positiveSide (T-E)).eval f = branchWeight t e
  rw [h,hT,hE]
  rfl

private def polynomialPart (whole : Bool) (Q : Polynomial ℝ) (k : ℕ) (t e : ℝ) : ℝ :=
  if whole then (derivative^[k] (X*Q)).eval t
  else (derivative^[k] ((X-C e)^3*Q)).eval t * branchWeight t e

private def constantPart (whole : Bool) (Q : Polynomial ℝ) (k : ℕ) (e : ℝ) : ℝ :=
  if k = 0 then if whole then 1 else 1+e^3*Q.eval 0 else 0

private theorem originTrace_parts (whole : Bool) (Q : Polynomial ℝ) (k : ℕ) (t e : ℝ)
    (hw : whole = true → e = 1) (ht : t < 1) (apart : t ≠ e) :
    polynomialPart whole Q k t e + constantPart whole Q k e = originTrace (ProfileField.originShape whole e Q) k t := by
  cases whole with
  | false =>
    rcases lt_or_gt_of_ne apart with lt | gt
    · have h : ¬0 < t-e := by linarith
      simp only [polynomialPart,constantPart,Bool.false_eq_true,ite_false,originTrace,
        ProfileField.originShape,lt.le,ite_true,derivative_add_const,branchWeight,h,sub_zero,mul_one]
      ring
    · have h : 0 < t-e := by linarith
      simp only [polynomialPart,constantPart,Bool.false_eq_true,ite_false,originTrace,
        ProfileField.originShape,gt.not_ge,branchWeight,h,ite_true,sub_self,mul_zero,zero_add]
  | true =>
    have h : t ≤ e := by rw [hw rfl]; exact ht.le
    have one : (1 : Polynomial ℝ) = C 1 := by simp
    simpa only [polynomialPart,constantPart,ite_eq_left rfl,originTrace,ProfileField.originShape,h,
      ite_true,one,derivative_add_const] using
      (add_comm ((derivative^[k] (X*Q)).eval t) (if k = 0 then (1 : ℝ) else 0))

set_option maxHeartbeats 450000 in
private theorem originPolynomialJet_eval (d k : ℕ) (whole : Bool) (c : Tensor (Vec (d+1)))
    (t e : ℝ) (apart : t ≠ e) :
    scalar ((originPolynomialJet d k whole).eval (.cons c (.cons (fun _ => t) (.cons (fun _ => e) .nil)))) =
      (polynomialPart whole (shiftedPolynomial d c) k t e : ℂ) := by
  let o : Coord [] := fun j => Fin.elim0 j
  let src : Tuple Tensor [Vec (d+1),R0,R0] := .cons c (.cons (fun _ => t) (.cons (fun _ => e) .nil))
  let atIndex (j : Coord [d+1]) (u z : Coord []) : ∀ {q}, Variable [] _ q → Scalar q :=
    lookup o (.cons j (.cons u (.cons z .nil))) src
  let J : Expr (Variable [] [Vec (d+1),R0,R0]) .int := .var (.inputAxis .here 0)
  let T : Expr (Variable [] [Vec (d+1),R0,R0]) .real := .var (.entry Slot.here.next)
  let B : Expr (Variable [] [Vec (d+1),R0,R0]) .real := .var (.entry Slot.here.next.next)
  let Z : Expr (Variable [] [Vec (d+1),R0,R0]) .real := 0
  let raw (j : Coord [d+1]) (u z : Coord []) : ℂ :=
    ((if whole then c j * (originTerm J k 1 T Z).eval (atIndex j u z)
      else c j * (originTerm J k 3 T B).eval (atIndex j u z) *
        (1-JetSpline.positiveSide (T-B)).eval (atIndex j u z) : ℝ) : ℂ)
  have expand : scalar ((originPolynomialJet d k whole).eval src) = ∑ j, ∑ u, ∑ z, raw j u z := by
    cases whole <;> rfl
  have hraw (j : Coord [d+1]) (u z : Coord []) : raw j u z =
      ((if whole then c j * (derivative^[k] ((X^(j 0).val : Polynomial ℝ)*X)).eval t
      else c j * (derivative^[k] ((X^(j 0).val : Polynomial ℝ)*(X-C e)^3)).eval t * branchWeight t e : ℝ) : ℂ) := by
    have hJ : J.eval (atIndex j u z) = ((j 0).val : ℤ) := rfl
    have hT : T.eval (atIndex j u z) = t := rfl
    have hB : B.eval (atIndex j u z) = e := rfl
    have hZ : Z.eval (atIndex j u z) = 0 := rfl
    simp only [raw, originTerm_eval _ _ _ _ _ _ _ hJ, hT, hB, hZ, map_zero, sub_zero, pow_one,
      branchWeight_eval _ T B t e hT hB apart]
  rw [expand]
  simp only [scalar_sum, hraw, sumVector, ← Complex.ofReal_sum, polynomialPart]
  apply congrArg Complex.ofReal
  cases whole with
  | true =>
    have h := polynomialJet_sum d c k 1 t 0
    simp only [map_zero,sub_zero,pow_one] at h
    exact h
  | false =>
    simp only [Bool.false_eq_true,ite_false, ← Finset.sum_mul]
    exact congrArg (fun z : ℝ => z * branchWeight t e) (polynomialJet_sum d c k 3 t e)

private theorem originConstantJet_eval (d k : ℕ) (whole : Bool) (c : Tensor (Vec (d+1))) (t e : ℝ) :
    scalar ((originConstantJet d k whole).eval (.cons c (.cons (fun _ => t) (.cons (fun _ => e) .nil)))) =
      (constantPart whole (shiftedPolynomial d c) k e : ℂ) := by
  let env : Tuple Tensor [Vec (d+1),R0,R0] := .cons c (.cons (fun _ => t) (.cons (fun _ => e) .nil))
  let c₀ := (ShiftEnclosure.readAt (.here : Slot [Vec (d+1),R0,R0] _) 0).eval env
  have read (u : Coord []) : c₀ u = (shiftedPolynomial d c).eval 0 := by
    rw [show c₀ u = ShiftEnclosure.packedEntry c 0 0 from ShiftEnclosure.readAt_eval _ _ env u,
      shiftedPolynomial_eval_zero]
    rfl
  have raw : scalar ((originConstantJet d k whole).eval env) = ∑ _ : Coord [], ∑ u : Coord [],
      ((if k=0 then if whole then 1 else 1+e^3*c₀ u else 0 : ℝ) : ℂ) := by
    cases k <;> cases whole <;> rfl
  rw [raw]
  simp only [scalar_sum,read,constantPart]

set_option maxHeartbeats 550000 in
/-- The packed origin jet uses the differentiated polynomial inside the
edge and the constant tail outside it. -/
theorem originDerivative_eval (s : Layout) (degree k : ℕ) (whole : Bool) (w : Tensor (AxisData s degree))
    (t : ℝ) (hw : whole = true → ShiftEnclosure.packedEntry w (axisOffset s) 2 = 1)
    (ht : t < 1) (apart : t ≠ ShiftEnclosure.packedEntry w (axisOffset s) 2) :
    let e := ShiftEnclosure.packedEntry w (axisOffset s) 2
    let Q := originPolynomial s degree w
    ((originDerivative s degree k whole).eval (.cons w (.cons (fun _ => t) .nil))).get .here
      (fun j => Fin.elim0 j) = (originTrace (ProfileField.originShape whole e Q) k t : ℂ) := by
  intro e Q
  let env : Tuple Tensor [AxisData s degree,R0] := .cons w (.cons (fun _ => t) .nil)
  let cs : Tensor (Vec (degree+1)) :=
    (ShiftEnclosure.slice (.here : Slot [AxisData s degree,R0] _) (axisOffset s+3)).eval env
  have hQ : shiftedPolynomial degree cs = Q := by
    simp only [shiftedPolynomial,Q,originPolynomial]
    refine Finset.sum_congr rfl fun i _ => congrArg (monomial i.val) ?_
    exact ShiftEnclosure.slice_packedEntry _ env _
      (show (axisOffset s+3)+(degree+1) ≤ (AxisData s degree).shape.head! from le_rfl) i
  have prep : (originInputs s degree).eval env = .cons cs (.cons (fun _ => t) (.cons (fun _ => e) .nil)) := by
    let read := (ShiftEnclosure.readAt (.here : Slot [AxisData s degree,R0] _) (axisOffset s+2)).eval env
    change (Tuple.cons cs (.cons (fun _ => t) (.cons read .nil)) : Tuple Tensor [Vec (degree+1),R0,R0]) = _
    have he (o : Coord []) : read o = e := by
      rw [show read o = ShiftEnclosure.packedEntry w 0 (axisOffset s+2) from ShiftEnclosure.readAt_eval _ _ env o]
      simp only [e,ShiftEnclosure.packedEntry,Nat.zero_add]
    rw [funext he]
  change scalar ((originDerivative s degree k whole).eval env) = _
  unfold originDerivative
  rw [TensorMap.pipeMaps_eval,prep,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval, add_eval,
    originPolynomialJet_eval degree k whole cs t e apart,originConstantJet_eval,hQ,← Complex.ofReal_add]
  exact congrArg Complex.ofReal (originTrace_parts whole Q k t e hw ht apart)

end
end AlpogeBuckmaster.Translation.ReducedJet
