import Certificate.EnergyLeafInterval
import Translation.EnergyLeafMomentPolynomial
import Translation.CellCalculusBases
import Translation.ModeCoverPieceReplay

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open NumericalCertificates Polynomial
open Breakdown.CellCert.Reduction
open MomentPolynomial (decode)
open private intervalSqrt intervalCoeff intervalScale intervalRemainder from Certificate.EnergyLeafInterval

noncomputable section

private theorem intervalSqrt_eval (a : RealMap P) (w : Tensor P) :
    readReal (intervalSqrt a) w = Real.sqrt (readReal a w) := by
  unfold intervalSqrt readReal
  rw [TensorMap.pipeMaps_eval]
  generalize a.eval (.cons w .nil) = v
  cases v with
  | cons x t =>
    cases t
    let _ : Unique (Coord []) := ⟨⟨zeroCoord⟩, fun _ => funext fun i => Fin.elim0 i⟩
    change (∑ u : Coord [], Real.sqrt (x u)) = Real.sqrt (x zeroCoord)
    exact Fintype.sum_unique _

private theorem intervalCoeff_eval (a : MomentPolynomial P) (w : Tensor P) (i : ℕ) :
    readReal (intervalCoeff a i) w = (decode a w).coeff i := by
  induction a with
  | nil => simp [intervalCoeff, realSum]
  | cons t ts ih =>
    change readReal (realAdd (if t.1 = i then t.2 else realLiteral 0) (intervalCoeff ts i)) w = _
    rw [realAdd_eval, ih, MomentPolynomial.decode_cons, Polynomial.coeff_add, Polynomial.coeff_monomial_apply]
    by_cases h : t.1 = i <;> simp [h]

private theorem intervalScale_eval (s : RealMap P) (a : MomentPolynomial P) (w : Tensor P) :
    decode (intervalScale s a) w = readReal s w • decode a w := by
  induction a with
  | nil => simp [intervalScale]
  | cons t ts ih =>
    change decode ((t.1, realMul s t.2) :: intervalScale s ts) w = _
    simp only [MomentPolynomial.decode_cons, realMul_eval, ih, smul_add, smul_monomial, smul_eq_mul]

private theorem decode_flatMap (xs : List α) (f : α → MomentPolynomial P) (w : Tensor P) :
    decode (xs.flatMap f) w = (xs.map fun x => decode (f x) w).sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons, MomentPolynomial.decode_append, List.map_cons, List.sum_cons, ih]

private theorem intervalPair_eval (a b : MomentPolynomial P) (lo hi : RealMap P)
    (w : Tensor P) (h : readReal lo w ≤ readReal hi w) :
    readReal ((a.mul b).moment lo hi) w =
      polyPair (fun _ => 1) (readReal lo w) (readReal hi w) (decode a w) (decode b w) := by
  rw [MomentPolynomial.moment_eval, ← integral_Icc_eval h, MomentPolynomial.decode_mul, polyPair]
  simp only [one_mul, Polynomial.eval_mul]

private theorem intervalRemainder_eval (lo hi : RealMap P) (n : ℕ)
    (p : Fin n → MomentPolynomial P) (w : Tensor P) (h : readReal lo w ≤ readReal hi w) :
    decode (intervalRemainder lo hi n p) w = X ^ n -
      ∑ i : Fin n, polyPair (fun _ => 1) (readReal lo w) (readReal hi w)
        (X ^ n) (decode (p i) w) • decode (p i) w := by
  simp only [intervalRemainder, MomentPolynomial.decode_append, MomentPolynomial.decode_monic,
    decode_flatMap, MomentPolynomial.decode_neg, intervalScale_eval, intervalPair_eval _ _ _ _ w h]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange, Finset.sum_neg_distrib,
    sub_eq_add_neg]

/-- The computed polynomial equals the paper's canonical unweighted family. -/
theorem intervalPolynomial_decode (lo hi : RealMap P) (n : ℕ) (w : Tensor P)
    (h : readReal lo w < readReal hi w) :
    decode (intervalPolynomial lo hi n) w =
      orthoFamily (fun _ => 1) (readReal lo w) (readReal hi w) n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let family := orthoFamily (fun _ => 1) (readReal lo w) (readReal hi w)
    let q := intervalRemainder lo hi n (fun i => intervalPolynomial lo hi i.val)
    let s := realDiv (realLiteral 1) (intervalSqrt ((q.mul q).moment lo hi))
    have hq : decode q w = X ^ n -
        ∑ i : Fin n, polyPair (fun _ => 1) (readReal lo w) (readReal hi w) (X ^ n) (family i) •
          family i := by
      rw [show q = intervalRemainder lo hi n (fun i => intervalPolynomial lo hi i.val) from rfl,
        intervalRemainder_eval _ _ _ _ _ h.le]
      simp only [ih _ (Fin.isLt _), family]
    have hscale : readReal s w =
        (Real.sqrt (polyPair (fun _ => 1) (readReal lo w) (readReal hi w) (decode q w) (decode q w)))⁻¹ := by
      simp only [s, realDiv_eval, realLiteral_eval, Int.cast_one, intervalSqrt_eval,
        intervalPair_eval _ _ _ _ w h.le, one_div]
    have hf : family n = readReal s w • decode q w := by
      unfold family
      rw [hscale, hq, orthoFamily]
    have hcoeff (i : ℕ) :
        readReal (realMul s (intervalCoeff q i)) w = (family n).coeff i := by
      rw [realMul_eval, intervalCoeff_eval, hf, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [intervalPolynomial]
    change decode ((List.finRange (n+1)).map fun i =>
      (i.val, realMul s (intervalCoeff q i.val))) w = family n
    simp only [MomentPolynomial.decode, List.map_map]
    rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]
    change (∑ i : Fin (n+1), Polynomial.monomial i.val
      (readReal (realMul s (intervalCoeff q i.val)) w)) = family n
    simp only [hcoeff]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.monomial i ((family n).coeff i))]
    have hdeg : (family n).natDegree = n :=
      ((CellCalculusLayout.orthoFamily_spec continuous_const h (fun _ _ => zero_lt_one)).1 n).1
    simpa only [hdeg] using (Polynomial.as_sum_range (family n)).symm

/-- The vector holds exactly the coefficients read by the native face calculus. -/
theorem intervalTest_eval (lo hi : RealMap P) (n : ℕ) (w : Tensor P)
    (h : readReal lo w < readReal hi w) (i : Fin (n+1)) :
    ((intervalTest lo hi n).eval (.cons w .nil)).get .here (vecCoord i) =
      CellCalculusLayout.intervalCoef (readReal lo w) (readReal hi w) n i.val := by
  rw [intervalTest, ModeCoverPieceReplay.amplitudeVector_eval]
  change readReal (intervalCoeff (intervalPolynomial lo hi n) i.val) w = _
  simp only [intervalCoeff_eval, intervalPolynomial_decode _ _ _ _ h,
    CellCalculusLayout.intervalCoef]

end
end AlpogeBuckmaster.Translation.EnergyLeaf
