import NumericalCertificates.Auxiliary
import Certificate.JetSpline
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.JetSpline
open NumericalCertificates Breakdown.CertCell.GivenShape Polynomial
noncomputable section

variable {V : Kind → Type} (env : ∀ {k}, V k → Scalar k)

/-- The coefficient computed by the DSL for a single affine power. -/
theorem affinePower_coeff (p k : ℕ) (z s : Expr V .real) :
    (((affinePower p k z s).eval env : ℝ) : ℂ) =
      ((C ((z.eval env : ℝ) : ℂ) + C ((s.eval env : ℝ) : ℂ) * X)^p).coeff k := by
  rw [coeff_affine_pow]
  change (((((p.choose k : ℤ) : ℝ) * (z.eval env : ℝ)^(p-k) * (s.eval env : ℝ)^k) : ℝ) : ℂ) = _
  push_cast
  rfl

private theorem coeff_product (P Q : Polynomial ℂ) (k : ℕ) :
    (P*Q).coeff k = ∑ j ∈ Finset.range (k+1), P.coeff j * Q.coeff (k-j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Every order in the bubble stencil gives the physical polynomial derivative
at the query, including either one-sided endpoint and orders above its degree. -/
theorem bubble_derivative (depth s k : ℕ) (z lo hi : Expr V .real) :
    (((bubble depth s k z lo hi).eval env : ℝ) : ℂ) =
      (derivative^[k] (bubblePoly depth s (lo.eval env) (hi.eval env))).eval ((z.eval env : ℝ) : ℂ) := by
  let A : Polynomial ℂ := C (((z-lo).eval env : ℝ) : ℂ) + C (1 : ℂ) * X
  let B : Polynomial ℂ := C (((hi-z).eval env : ℝ) : ℂ) + C (-1 : ℂ) * X
  let D : Polynomial ℂ := C (((z-(hi+lo)/2).eval env : ℝ) : ℂ) + C (1 : ℂ) * X
  have translated : taylor ((z.eval env : ℝ) : ℂ) (bubblePoly depth s (lo.eval env) (hi.eval env)) =
      A^depth * (B^depth * D^s) := by
    simp only [bubblePoly, taylor_apply, mul_comp, pow_comp, sub_comp, X_comp, C_comp, mul_pow]
    change _ = (C (((z.eval env : ℝ) - lo.eval env : ℝ) : ℂ) + C 1 * X)^depth *
      ((C (((hi.eval env : ℝ) - z.eval env : ℝ) : ℂ) + C (-1) * X)^depth *
        (C (((z.eval env : ℝ) - (hi.eval env + lo.eval env)/2 : ℝ) : ℂ) + C 1 * X)^s)
    rw [add_comm (hi.eval env : ℝ) (lo.eval env : ℝ)]
    push_cast
    simp only [map_sub, map_neg, map_one, one_mul, neg_mul]
    ring
  rw [← factorial_mul_taylor_coeff, translated, coeff_product]
  change (↑(((k.factorial : ℤ) : ℝ) * (Expr.sumRange _ _).eval env) : ℂ) = _
  rw [Expr.eval_sumRange]
  push_cast
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro j _
  change (↑(((affinePower depth j (z-lo) 1).eval env : ℝ) * (Expr.sumRange _ _).eval env) : ℂ) = _
  rw [Complex.ofReal_mul, Expr.eval_sumRange, Complex.ofReal_sum, affinePower_coeff, coeff_product]
  apply congrArg (_ * ·)
  apply Finset.sum_congr rfl
  intro l _
  change (↑(((affinePower depth l (hi-z) (-1)).eval env : ℝ) *
    (affinePower s _ (z-(hi+lo)/2) 1).eval env) : ℂ) = _
  rw [Complex.ofReal_mul, affinePower_coeff, affinePower_coeff]
  rfl

/-- Coefficients of the paper's endpoint Hermite polynomial after a change
to an affine local coordinate. -/
private theorem jetUnit_coeff (depth p k : ℕ) (a b : ℂ) :
    ((jetUnit depth p).comp (C a + C b * X)).coeff k =
      ((p.factorial : ℂ)⁻¹) * ∑ s ∈ Finset.range (depth-p),
        ((depth-1+s).choose s : ℂ) *
          ∑ j ∈ Finset.range (k+1), ((C a+C b*X)^(p+s)).coeff j *
            ((C (1-a)+C (-b)*X)^depth).coeff (k-j) := by
  let A : Polynomial ℂ := C a + C b * X
  let B : Polynomial ℂ := C (1-a)+C (-b)*X
  have hB : 1-A=B := by simp [A,B]; ring
  have hP : (jetUnit depth p).comp A =
      C (p.factorial : ℂ)⁻¹ * ∑ s ∈ Finset.range (depth-p),
        C ((depth-1+s).choose s : ℂ) * (A^(p+s) * B^depth) := by
    simp only [jetUnit, mul_comp, pow_comp, sub_comp, one_comp, X_comp, C_comp, sum_comp, hB, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [pow_add]
    ring
  rw [hP, coeff_C_mul, finsetSum_coeff]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [coeff_C_mul, coeff_product]

private theorem nodal_taylor_coeff (depth p k : ℕ) (u w : Expr V .real) :
    (((nodal depth p k u w).eval env : ℝ) : ℂ) =
      (k.factorial : ℂ) * ((w.eval env : ℝ) : ℂ)^p *
      ((jetUnit depth p).comp (C ((u.eval env : ℝ) : ℂ) +
        C (((w.eval env : ℝ) : ℂ)⁻¹) * X)).coeff k := by
  rw [jetUnit_coeff]
  change (↑((((k.factorial : ℤ) : ℝ) * (w.eval env : ℝ)^p / ((p.factorial : ℤ) : ℝ)) *
     (Expr.sumRange _ _).eval env) : ℂ) = _
  rw [Expr.eval_sumRange]
  push_cast
  rw [div_eq_mul_inv, mul_assoc]
  congr 2
  apply Finset.sum_congr rfl
  intro s _
  change (↑((((depth-1+s).choose s : ℤ) : ℝ) * (Expr.sumRange _ _).eval env) : ℂ) = _
  rw [Complex.ofReal_mul, Expr.eval_sumRange, Complex.ofReal_sum]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (↑(((affinePower (p+s) j u (1/w)).eval env : ℝ) *
    ((affinePower depth (k-j) (1-u) (-1/w)).eval env : ℝ)) : ℂ) = _
  rw [Complex.ofReal_mul, affinePower_coeff, affinePower_coeff]
  have a : ((1/w : Expr V .real).eval env : ℝ) = 1 / (w.eval env : ℝ) := rfl
  have b : ((1-u : Expr V .real).eval env : ℝ) = 1 - (u.eval env : ℝ) := rfl
  have c : ((-1/w : Expr V .real).eval env : ℝ) = -1 / (w.eval env : ℝ) := rfl
  rw [a, b, c]
  push_cast
  simp [div_eq_mul_inv]

/-- Changing the scalar expressions for a normalized coordinate or signed width
preserves the nodal derivative whenever their interpreted values agree. -/
theorem nodal_eval_congr (depth p k : ℕ) (u w u' w' : Expr V .real)
    (hu : u.eval env = u'.eval env) (hw : w.eval env = w'.eval env) :
    (nodal depth p k u w).eval env = (nodal depth p k u' w').eval env := by
  apply Complex.ofReal_injective
  rw [nodal_taylor_coeff, nodal_taylor_coeff, hu, hw]

/-- Physical derivatives of the left Hermite basis at every query. -/
theorem nodalLeft_derivative (depth p k : ℕ) (z lo hi : Expr V .real) :
    (((nodal depth p k ((z-lo)/(hi-lo)) (hi-lo)).eval env : ℝ) : ℂ) =
      (derivative^[k] (nodalLeft depth p (lo.eval env) (hi.eval env))).eval ((z.eval env : ℝ) : ℂ) := by
  rw [nodal_taylor_coeff, ← factorial_mul_taylor_coeff]
  simp only [nodalLeft, taylor_apply, mul_comp, C_comp, comp_assoc, sub_comp, X_comp, coeff_C_mul]
  rw [mul_assoc]
  simp only [Complex.ofReal_pow]
  apply congrArg (fun v : ℂ => (k.factorial : ℂ) * ((((hi.eval env : ℝ) - lo.eval env : ℝ) : ℂ)^p * v))
  apply congrArg (fun Q : Polynomial ℂ => ((jetUnit depth p).comp Q).coeff k)
  change C (↑(((z.eval env : ℝ) - lo.eval env) / ((hi.eval env : ℝ) - lo.eval env)) : ℂ) +
    C (↑((hi.eval env : ℝ) - lo.eval env) : ℂ)⁻¹ * X = _
  push_cast
  simp only [div_eq_mul_inv, map_mul, map_sub]
  ring

/-- Physical derivatives of the right Hermite basis, using its signed
width and the coordinate measured from the right endpoint. -/
theorem nodalRight_derivative (depth p k : ℕ) (z lo hi : Expr V .real) :
    (((nodal depth p k ((hi-z)/(hi-lo)) (lo-hi)).eval env : ℝ) : ℂ) =
      (derivative^[k] (nodalRight depth p (lo.eval env) (hi.eval env))).eval ((z.eval env : ℝ) : ℂ) := by
  rw [nodal_taylor_coeff, ← factorial_mul_taylor_coeff]
  simp only [nodalRight, taylor_apply, mul_comp, C_comp, comp_assoc, sub_comp, X_comp, coeff_C_mul]
  rw [mul_assoc]
  simp only [Complex.ofReal_pow]
  apply congrArg (fun v : ℂ => (k.factorial : ℂ) * ((((lo.eval env : ℝ) - hi.eval env : ℝ) : ℂ)^p * v))
  apply congrArg (fun Q : Polynomial ℂ => ((jetUnit depth p).comp Q).coeff k)
  change C (↑(((hi.eval env : ℝ) - z.eval env) / ((hi.eval env : ℝ) - lo.eval env)) : ℂ) +
    C (↑((lo.eval env : ℝ) - hi.eval env) : ℂ)⁻¹ * X = _
  push_cast
  rw [show ((lo.eval env : ℝ) : ℂ) - ↑(hi.eval env : ℝ) =
    -(↑(hi.eval env : ℝ) - ↑(lo.eval env : ℝ) : ℂ) by ring, inv_neg]
  simp only [div_eq_mul_inv, map_mul, map_sub, map_neg]
  ring

end
end AlpogeBuckmaster.Translation.JetSpline
