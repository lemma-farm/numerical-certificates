import Translation.CreditPatchTrace
import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode Breakdown.CertCell Polynomial
open scoped NNReal
noncomputable section

abbrev PhysicalTestCoefficients (tests dr dz : Nat) : TensorTy := ⟨.real, [tests, dr+1, dz+1]⟩

private def coefficient (A : Tensor (PhysicalTestCoefficients tests dr dz))
    (i : Fin tests) (a : Fin (dr+1)) (b : Fin (dz+1)) : ℝ :=
  A (SignedTree.formCoord i a b)

private def normalized (lo span u : ℝ) : ℝ := min 1 (max 0 ((u-lo)/span))

private def taper (u : ℝ) (power : ℕ) : ℝ := u^power * (1-u)

/-- Evaluate the shared coefficients in clamped coordinates, with factors that
vanish at both radial sides and the top. -/
def physicalTest (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (i : Fin P.testCount) (p : ℝ × ℝ) : ℝ :=
  let s := normalized P.inner (P.outer-P.inner) p.1
  let t := normalized 0 P.height p.2
  ∑ a : Fin (dr+1), ∑ b : Fin (dz+1), coefficient A i a b * (taper s (a.val+1) * taper t b.val)

private def taperSlope (span : ℝ) (power : ℕ) : ℝ≥0 := (power : ℝ≥0) * ‖span⁻¹‖₊ + ‖span⁻¹‖₊

private def rowSlope (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (i : Fin P.testCount) : ℝ≥0 :=
  ∑ a : Fin (dr+1), ∑ b : Fin (dz+1), ‖coefficient A i a b‖₊ *
    (taperSlope (P.outer-P.inner) (a.val+1) + taperSlope P.height b.val)

/-- A common global Lipschitz constant computed from the coefficient table and the patch dimensions. -/
def physicalTestSlope (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz)) :
    ℝ≥0 := ∑ i, rowSlope P A i

def withPhysicalTests (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz)) :
    Bridge.CreditPatch := { P with test := physicalTest P A, testSlope := physicalTestSlope P A }

private theorem normalized_mem (lo span u : ℝ) : normalized lo span u ∈ Set.Icc 0 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem normalized_lipschitz (lo span : ℝ) :
    LipschitzWith ‖span⁻¹‖₊ (normalized lo span) := by
  have affine : LipschitzWith ‖span⁻¹‖₊ (fun u : ℝ => (u-lo)/span) := by
    apply LipschitzWith.of_dist_le_mul
    intro p q
    have difference : p-lo-(q-lo) = p-q := by ring
    rw [Real.dist_eq, Real.dist_eq, div_eq_mul_inv, div_eq_mul_inv, ← sub_mul, abs_mul,
      coe_nnNorm, Real.norm_eq_abs, difference, mul_comm |span⁻¹|]
  exact (affine.const_max 0).const_min 1

private theorem normalized_eq (lo hi u : ℝ) (hw : lo < hi) (lower : lo ≤ u) (upper : u ≤ hi) :
    normalized lo (hi-lo) u = (u-lo)/(hi-lo) := by
  have span : 0 < hi-lo := sub_pos.mpr hw
  rw [normalized, max_eq_right (div_nonneg (sub_nonneg.mpr lower) span.le)]
  exact min_eq_right ((div_le_one span).mpr (sub_le_sub_right upper lo))

private theorem lipschitz_mul_unit {α : Type*} [PseudoMetricSpace α] {f g : α → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (boundF : ∀ x, |f x| ≤ 1) (boundG : ∀ x, |g x| ≤ 1) :
    LipschitzWith (K+L) (fun x => f x * g x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hF : |f x - f y| ≤ (K : ℝ) * dist x y := by simpa [Real.dist_eq] using hf.dist_le_mul x y
  have hG : |g x - g y| ≤ (L : ℝ) * dist x y := by simpa [Real.dist_eq] using hg.dist_le_mul x y
  rw [Real.dist_eq, NNReal.coe_add, add_mul]
  calc
    |f x*g x - f y*g y| = |(f x-f y)*g x + f y*(g x-g y)| := by congr 1; ring
    _ ≤ |(f x-f y)*g x| + |f y*(g x-g y)| := abs_add_le _ _
    _ ≤ (K : ℝ) * dist x y + (L : ℝ) * dist x y := by
      rw [abs_mul, abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (boundG x)).trans hF)
        ((mul_le_of_le_one_left (abs_nonneg _) (boundF y)).trans hG)

private theorem unit_pow_bound {u : ℝ} (hu : u ∈ Set.Icc 0 1) (power : ℕ) : |u^power| ≤ 1 := by
  rw [abs_of_nonneg (pow_nonneg hu.1 _)]
  exact pow_le_one₀ hu.1 hu.2

private theorem unit_sub_bound {u : ℝ} (hu : u ∈ Set.Icc 0 1) : |1-u| ≤ 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact sub_le_self _ hu.1

private theorem lipschitz_pow_unit {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (bounds : ∀ x, f x ∈ Set.Icc 0 1) (power : ℕ) :
    LipschitzWith ((power : ℝ≥0)*K) (fun x => f x ^ power) := by
  induction power with
  | zero => simpa only [Nat.cast_zero, zero_mul, pow_zero] using LipschitzWith.const (α := α) (1 : ℝ)
  | succ n ih =>
    simpa only [pow_succ, Nat.cast_succ, add_mul, one_mul] using
      lipschitz_mul_unit ih hf (fun x => unit_pow_bound (bounds x) n) (fun x => by
        simpa only [pow_one] using unit_pow_bound (bounds x) 1)

private theorem taper_lipschitz (lo span : ℝ) (power : ℕ) :
    LipschitzWith (taperSlope span power) (fun x => taper (normalized lo span x) power) := by
  have h := normalized_lipschitz lo span
  have sub : LipschitzWith ‖span⁻¹‖₊ (fun x => 1 - normalized lo span x) := by
    simpa only [zero_add] using (LipschitzWith.const (1 : ℝ)).sub h
  exact lipschitz_mul_unit (lipschitz_pow_unit h (normalized_mem lo span) power) sub
    (fun x => unit_pow_bound (normalized_mem lo span x) power)
    (fun x => unit_sub_bound (normalized_mem lo span x))

private theorem taper_bound {u : ℝ} (h : u ∈ Set.Icc 0 1) (power : ℕ) : |taper u power| ≤ 1 := by
  rw [taper, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unit_sub_bound h)).trans (unit_pow_bound h power)

private theorem lipschitz_const_mul {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {K : ℝ≥0}
    (hf : LipschitzWith K f) (c : ℝ) : LipschitzWith (‖c‖₊ * K) (fun x => c * f x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← mul_sub, abs_mul, NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using hf.dist_le_mul x y) (abs_nonneg _)

private theorem lipschitz_sum {α J : Type*} [PseudoMetricSpace α] [Fintype J]
    {f : J → α → ℝ} {K : J → ℝ≥0} (h : ∀ j, LipschitzWith (K j) (f j)) :
    LipschitzWith (∑ j, K j) (fun x => ∑ j, f j x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← Finset.sum_sub_distrib, NNReal.coe_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  simpa [Real.dist_eq] using (h j).dist_le_mul x y

theorem physicalTest_lipschitz (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (i : Fin P.testCount) : LipschitzWith (physicalTestSlope P A) (physicalTest P A i) := by
  have row : LipschitzWith (rowSlope P A i) (physicalTest P A i) := by
    unfold physicalTest rowSlope
    apply lipschitz_sum
    intro a
    apply lipschitz_sum
    intro b
    apply lipschitz_const_mul
    have first := (taper_lipschitz P.inner (P.outer-P.inner) (a.val+1)).comp
      (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : ℝ × ℝ → ℝ))
    have second := (taper_lipschitz 0 P.height b.val).comp
      (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℝ × ℝ → ℝ))
    simp only [mul_one, Function.comp_def] at first second
    exact lipschitz_mul_unit first second
      (fun p => taper_bound (normalized_mem _ _ p.1) _) (fun p => taper_bound (normalized_mem _ _ p.2) _)
  exact row.weaken (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))

/-- These are the three test-geometry fields of `Bridge.IsCreditPatch`. -/
theorem physicalTests_geometry (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (width_pos : P.inner < P.outer) (height_pos : 0 < P.height) :
    let Q := withPhysicalTests P A
    (∀ i, LipschitzWith Q.testSlope (Q.test i)) ∧
    (∀ i z, Q.test i (Q.inner,z) = 0 ∧ Q.test i (Q.outer,z) = 0) ∧
    ∀ i r, Q.test i (r,Q.height) = 0 := by
  refine ⟨physicalTest_lipschitz P A, ?_, ?_⟩
  · intro i z
    change physicalTest P A i (P.inner,z) = 0 ∧ physicalTest P A i (P.outer,z) = 0
    have inner : normalized P.inner (P.outer-P.inner) P.inner = 0 := by simp [normalized]
    have outer : normalized P.inner (P.outer-P.inner) P.outer = 1 := by
      simp [normalized, (sub_pos.mpr width_pos).ne']
    simp [physicalTest, taper, inner, outer]
  · intro i r
    change physicalTest P A i (r,P.height) = 0
    have top : normalized 0 P.height P.height = 1 := by simp [normalized, height_pos.ne']
    simp [physicalTest, taper, top]

private def radialPolynomial (P : Bridge.CreditPatch) : ℝ[X] := C ((P.outer-P.inner)⁻¹) * (X - C P.inner)

private def bottomPolynomial (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (i : Fin P.testCount) : ℝ[X] :=
  ∑ a : Fin (dr+1), C (coefficient A i a 0) * ((radialPolynomial P)^(a.val+1) * (1-radialPolynomial P))

/-- Coefficients in powers of the physical radius, shared by every bottom segment. -/
def physicalBottomCoefficients (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz)) :
    Tensor (Mat P.testCount (dr+3)) := fun o => (bottomPolynomial P A (o 0)).coeff (o 1).val

private theorem bottom_degree (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (i : Fin P.testCount) : (bottomPolynomial P A i).natDegree ≤ dr+2 := by
  have radialDegree : (radialPolynomial P).natDegree ≤ 1 := by
    unfold radialPolynomial
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (by simp))
  have taperDegree : (1 - radialPolynomial P).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) radialDegree)
  apply natDegree_sum_le_of_forall_le
  intro a _
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (le_trans
    (add_le_add (natDegree_pow_le_of_le _ radialDegree) taperDegree) ?_))
  have := a.isLt
  omega

private theorem bottomPolynomial_eval (P : Bridge.CreditPatch)
    (A : Tensor (PhysicalTestCoefficients P.testCount dr dz)) (i : Fin P.testCount) (r : ℝ)
    (width_pos : P.inner < P.outer) (lo : P.inner ≤ r) (hi : r ≤ P.outer) :
    (bottomPolynomial P A i).eval r = physicalTest P A i (r,0) := by
  have zeroPower (b : Fin (dz+1)) : (0 : ℝ)^b.val = if b = 0 then 1 else 0 := by
    by_cases h : b = 0
    · simp [h]
    · simp [h, zero_pow (fun e => h (Fin.ext e))]
  simp only [bottomPolynomial, physicalTest, radialPolynomial, taper, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, normalized_eq P.inner P.outer r width_pos lo hi]
  have hzero : normalized 0 P.height 0 = 0 := by simp [normalized]
  simp only [hzero, zeroPower, sub_zero, mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    div_eq_mul_inv, mul_comm (P.outer-P.inner)⁻¹]

theorem physicalTests_bottom (P : Bridge.CreditPatch) (A : Tensor (PhysicalTestCoefficients P.testCount dr dz))
    (width_pos : P.inner < P.outer) (i : Fin P.testCount) (r : ℝ) (lo : P.inner ≤ r) (hi : r ≤ P.outer) :
    (withPhysicalTests P A).test i (r,0) = evalRow (physicalBottomCoefficients P A) i r := by
  change physicalTest P A i (r,0) = ∑ j : Fin (dr+3), (bottomPolynomial P A i).coeff j.val * r^j.val
  rw [← bottomPolynomial_eval P A i r width_pos lo hi,
    Fin.sum_univ_eq_sum_range (fun j => (bottomPolynomial P A i).coeff j * r^j)]
  exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (bottom_degree P A i)) r

/-- The exact bottom table uses the format required by `traceExpansion_of_checks`. -/
theorem physicalTests_bottom_on_segments (P : Bridge.CreditPatch)
    (A : Tensor (PhysicalTestCoefficients P.testCount dr dz)) (width_pos : P.inner < P.outer)
    (inside : ∀ s, P.inner ≤ (P.segment s).lower ∧ (P.segment s).upper ≤ P.outer) :
    ∀ i s r, (P.segment s).lower ≤ r → r ≤ (P.segment s).upper →
      (withPhysicalTests P A).test i (r,0) = evalRow (physicalBottomCoefficients P A) i r :=
  fun i s r lo hi => physicalTests_bottom P A width_pos i r ((inside s).1.trans lo) (hi.trans (inside s).2)

end
end AlpogeBuckmaster.Translation.CreditPatch
