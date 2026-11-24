import Translation.EnergyLeafMomentData
import Translation.EnergyLeafBasis

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates Polynomial
noncomputable section

namespace MomentPolynomial

@[simp] theorem decode_nil (w : Tensor P) : decode ([] : MomentPolynomial P) w = 0 := rfl

@[simp] theorem decode_cons (x : ℕ × RealMap P) (a : MomentPolynomial P) (w : Tensor P) :
    decode (x :: a) w = Polynomial.monomial x.1 (readReal x.2 w) + a.decode w := rfl

@[simp] theorem decode_append (a b : MomentPolynomial P) (w : Tensor P) :
    (a ++ b).decode w = a.decode w + b.decode w := by
  simp [decode]

@[simp] theorem decode_const (a : RealMap P) (w : Tensor P) :
    (constant a).decode w = C (readReal a w) := by simp [constant, Polynomial.monomial_zero_left]

@[simp] theorem decode_monic (n : ℕ) (w : Tensor P) :
    (monic (P := P) n).decode w = (X : Polynomial ℝ)^n := by
  simp [monic, ← Polynomial.C_mul_X_pow_eq_monomial]

@[simp] theorem decode_mul (a b : MomentPolynomial P) (w : Tensor P) :
    (a.mul b).decode w = a.decode w * b.decode w := by
  have left (x : ℕ × RealMap P) (bs : MomentPolynomial P) :
      decode (bs.map (fun y => (x.1 + y.1, realMul x.2 y.2))) w =
        Polynomial.monomial x.1 (readReal x.2 w) * decode bs w := by
    induction bs with
    | nil => simp
    | cons y ys ih =>
      simp only [List.map_cons, decode_cons, mul_add, Polynomial.monomial_mul_monomial,
        realMul_eval, ih]
  induction a with
  | nil => simp [mul]
  | cons x xs ih =>
    change decode (b.map (fun y => (x.1+y.1,realMul x.2 y.2)) ++ mul xs b) w =
      decode (x :: xs) w * decode b w
    rw [decode_append,left,ih,decode_cons,add_mul]

@[simp] theorem decode_neg (a : MomentPolynomial P) (w : Tensor P) :
    (a.neg).decode w = -(a.decode w) := by
  induction a with
  | nil => simp [neg]
  | cons x xs ih =>
    change decode ((x.1,realNeg x.2) :: neg xs) w = -(decode (x :: xs) w)
    simp only [decode_cons, ih, realNeg_eval, map_neg, neg_add_rev, add_comm]

@[simp] theorem decode_derivative (a : MomentPolynomial P) (w : Tensor P) :
    (a.derivative).decode w = Polynomial.derivative (a.decode w) := by
  induction a with
  | nil => simp [derivative]
  | cons x xs ih =>
    change decode ((x.1-1,realMul (realLiteral x.1) x.2) :: derivative xs) w =
      Polynomial.derivative (decode (x :: xs) w)
    simp only [decode_cons, ih, Polynomial.derivative_add, Polynomial.derivative_monomial, realMul_eval,
      realLiteral_eval,Int.cast_natCast,mul_comm]

@[simp] theorem value_eval (a : MomentPolynomial P) (x : RealMap P) (w : Tensor P) :
    readReal (a.value x) w = (a.decode w).eval (readReal x w) := by
  induction a with
  | nil => simp [value]
  | cons t ts ih =>
    simp only [value, realSum_eval, List.map_cons, List.sum_cons, decode_cons, Polynomial.eval_add,
      Polynomial.eval_monomial, realMul_eval, realPow_eval] at *
    exact congrArg (fun u => readReal t.2 w * readReal x w ^ t.1 + u) ih

private theorem polyMoment_eq_sum (a b : ℝ) (p : Polynomial ℝ) :
    polyMoment a b p = p.sum (fun i x => x * powerMoment a b i) := by
  rw [polyMoment, Polynomial.sum_def]
  symm
  apply Finset.sum_subset (fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi))))
  intro i _ h
  simp [Polynomial.notMem_support_iff.mp h]

private theorem polyMoment_add (a b : ℝ) (p q : Polynomial ℝ) :
    polyMoment a b (p+q) = polyMoment a b p + polyMoment a b q := by
  simp only [polyMoment_eq_sum]
  exact Polynomial.sum_add_index p q _ (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)

private theorem polyMoment_mono (a b x : ℝ) (i : ℕ) :
    polyMoment a b (Polynomial.monomial i x) = x * powerMoment a b i := by
  rw [polyMoment_eq_sum, Polynomial.sum_monomial_index]
  exact zero_mul _

@[simp] theorem moment_eval (a : MomentPolynomial P) (lo hi : RealMap P) (w : Tensor P) :
    readReal (a.moment lo hi) w = polyMoment (readReal lo w) (readReal hi w) (a.decode w) := by
  induction a with
  | nil => simp [moment, polyMoment_eq_sum]
  | cons t ts ih =>
    change readReal (realAdd
      (realMul t.2 (realDiv (realSub (realPow hi (t.1+1)) (realPow lo (t.1+1)))
        (realLiteral (t.1+1 : ℕ)))) (moment ts lo hi)) w = _
    simp only [realAdd_eval, realMul_eval, realDiv_eval, realSub_eval, realPow_eval, realLiteral_eval,
      decode_cons, polyMoment_add, polyMoment_mono, ih, powerMoment, Int.cast_natCast]
    push_cast
    rfl

theorem readReal_pipe (f : TensorMap [P] [T]) (a : RealMap T) (w : Tensor P) :
    readReal (f.pipeMaps a) w = readReal a ((f.eval (.cons w .nil)).get .here) := by
  unfold readReal
  rw [TensorMap.pipeMaps_eval]
  generalize f.eval (.cons w .nil) = v
  cases v with | cons x tail => cases tail; rfl

@[simp] theorem decode_basis (source : TensorMap [P] [RealNode.Mat count count])
    (j : Fin count) (w : Tensor P) :
    (basis source j).decode w =
       ∑ i ∈ Finset.range (j.val+1), Polynomial.monomial i
          (basisCoefficient ((source.eval (.cons w .nil)).get .here) j.val i) := by
  simp only [basis, decode, List.map_map, Function.comp_def, readReal_pipe, realEntry_eval]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange,
    ← Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i
      (basisCoefficient ((source.eval (.cons w .nil)).get .here) j.val i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [basisCoefficient, dite_eq_left ⟨j.isLt, i.isLt.trans_le (Nat.succ_le_of_lt j.isLt)⟩]
  rfl

end MomentPolynomial

end
end AlpogeBuckmaster.Translation.EnergyLeaf
