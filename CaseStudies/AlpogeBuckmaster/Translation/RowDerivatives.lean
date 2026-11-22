import Translation.CellPolynomials
import Certificate.CellRows

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

def powerSlope (u width : ℝ) (n : ℕ) : ℝ := n*u^(n-1)*2/width

/-- Evaluation of the scalar DSL expression used in both derivative terms. -/
theorem monomialDerivative_eval (u width : Expr V .real) (p : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (n : ℕ) (hn : p.eval env = n) :
    (monomialDerivative u width p).eval env = powerSlope (u.eval env) (width.eval env) n := by
  change (p.eval env : ℝ) * u.eval env ^ (p.eval env - 1).toNat * 2 / width.eval env = _
  rw [hn]
  have e : ((n : ℤ)-1).toNat = n-1 := by omega
  simp [powerSlope,e]

private theorem slope (a b x : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ => (((2*t-a-b)/(b-a))^n : ℝ))
      (powerSlope ((2*x-a-b)/(b-a)) (b-a) n) x := by
  have h := (((((hasDerivAt_id x).const_mul 2).sub_const a).sub_const b).div_const (b-a)).fun_pow n
  simpa [powerSlope,div_eq_mul_inv,mul_assoc] using h

def radialDerivative (P : CellPoly) (K : CellBox) (p : ℝ × ℝ) : ℂ :=
  ∑ i, ∑ j, P.coef i j * (powerSlope (K.refR p.1) (K.r₂-K.r₁) i : ℂ) * (K.refZ p.2 : ℂ)^j.val

def verticalDerivative (P : CellPoly) (K : CellBox) (p : ℝ × ℝ) : ℂ :=
  ∑ i, ∑ j, P.coef i j * (K.refR p.1 : ℂ)^i.val * (powerSlope (K.refZ p.2) (K.z₂-K.z₁) j : ℂ)

theorem deriv_radial (P : CellPoly) (K : CellBox) (p : ℝ × ℝ) :
    deriv (fun r => P.eval K (r,p.2)) p.1 = radialDerivative P K p := by
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h := (slope K.r₁ K.r₂ p.1 i.val).ofReal_comp
  simpa [CellBox.refR] using (h.const_mul (P.coef i j)).mul_const ((K.refZ p.2 : ℂ)^j.val)

theorem deriv_vertical (P : CellPoly) (K : CellBox) (p : ℝ × ℝ) :
    deriv (fun z => P.eval K (p.1,z)) p.2 = verticalDerivative P K p := by
  apply HasDerivAt.deriv
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  have h := (slope K.z₁ K.z₂ p.2 j.val).ofReal_comp
  simpa [CellBox.refZ] using h.const_mul (P.coef i j * (K.refR p.1 : ℂ)^i.val)

end
end AlpogeBuckmaster.Translation.CellRows
