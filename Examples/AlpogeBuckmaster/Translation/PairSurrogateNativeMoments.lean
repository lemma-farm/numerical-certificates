import Certificate.PairSurrogateNativeBudget
import Translation.PairSurrogatePolynomial

namespace AlpogeBuckmaster.Translation.PairSurrogate.Native

open NumericalCertificates RealNode ComplexNode TensorMap AssemblyGamma
open ComplexNode.CoordinateEvaluation
open Breakdown.CellCert.CellAnalysis
open private sum_cons from Auxiliary.EnergyLeafLowSlots
noncomputable section

private abbrev Degrees (e : ℕ) := Fin (e+1) × Fin (e+1)

private def coeff (x : Tensor (PolynomialCoefficients 1 e)) (u : Degrees e) : ℂ :=
  x (coefficientCoord 0 u.1 u.2)

private def squareMoment (x : Tensor (PolynomialCoefficients 1 e)) (K : CellBox) : ℝ :=
  ∑ u : Degrees e, ∑ v : Degrees e,
    ((coeff x u).re * (coeff x v).re + (coeff x u).im * (coeff x v).im) *
      (EnergyLeaf.powerMoment K.r₁ K.r₂ (u.1.val+v.1.val+1) *
        EnergyLeaf.powerMoment K.z₁ K.z₂ (u.2.val+v.2.val))

private theorem squareMoment_eq (x : Tensor (PolynomialCoefficients 1 e))
    (K : CellBox) (valid : IsCellBox K) :
    squareMoment x K = envelopeMoment K (physical (d := e) (fun a b => x (coefficientCoord 0 a b))) := by
  let E := physical (d := e) (fun a b => x (coefficientCoord 0 a b))
  let c (uv : Degrees e × Degrees e) := coeff x uv.1 * starRingEnd ℂ (coeff x uv.2)
  let r (uv : Degrees e × Degrees e) := uv.1.1.val + uv.2.1.val + 1
  let z (uv : Degrees e × Degrees e) := uv.1.2.val + uv.2.2.val
  have eval (p : ℝ × ℝ) :
      atPoint p E = ∑ u : Degrees e, coeff x u * (p.1 : ℂ)^u.1.val * (p.2 : ℂ)^u.2.val := by
    rw [Fintype.sum_prod_type, show atPoint p E = _ from physical_at _ p]
    rfl
  have expand (p : ℝ × ℝ) :
      atPoint p (MvPolynomial.X 0) * atPoint p E * starRingEnd ℂ (atPoint p E) =
        ∑ uv : Degrees e × Degrees e, c uv * (p.1 : ℂ)^r uv * (p.2 : ℂ)^z uv := by
    rw [eval p, show atPoint p (MvPolynomial.X 0) = (p.1 : ℂ) by simp [atPoint],
      Fintype.sum_prod_type (fun uv : Degrees e × Degrees e => c uv * (p.1 : ℂ)^r uv * (p.2 : ℂ)^z uv)]
    simp only [map_sum, map_mul, map_pow, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    simp only [c, r, z, pow_add, pow_one]
    ring
  symm
  change (finitePair K (MvPolynomial.X 0) E E).re = _
  rw [finitePair_eq K valid]
  simp_rw [expand]
  rw [EnergyLeaf.integral_rect_monomial_sum valid Finset.univ c r z, Fintype.sum_prod_type]
  unfold squareMoment
  simp only [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [c, r, z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, mul_zero, sub_zero, mul_neg, sub_neg_eq_add]

def momentArguments (x : Tensor (PolynomialCoefficients 1 e)) (K : CellBox) :
    Tuple Tensor [PolynomialCoefficients 1 e,R0,R0,R0,R0] :=
  .cons x (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂) (.cons (fun _ => K.z₁)
    (.cons (fun _ => K.z₂) .nil))))

private def intMoment (a b : ℝ) (n : ℤ) : ℝ :=
  (b ^ (n+1).toNat - a ^ (n+1).toNat) / ((n+1 : ℤ) : ℝ)

private theorem intMoment_eq (a b : ℝ) (n : ℕ) :
    intMoment a b (n : ℤ) = EnergyLeaf.powerMoment a b n := by
  have hs : (n : ℤ) + 1 = ((n+1 : ℕ) : ℤ) := by omega
  unfold intMoment EnergyLeaf.powerMoment
  rw [hs]
  simp

/-- Exact contraction of the same coefficient column that bounds the gradient error. -/
theorem envelopeIntegral_eval (x : Tensor (PolynomialCoefficients 1 e))
    (K : CellBox) (valid : IsCellBox K) :
    (envelopeIntegral e).eval (momentArguments x K) =
      .cons (fun _ => envelopeMoment K (physical (d := e) (fun a b => x (coefficientCoord 0 a b)))) .nil := by
  rw [← squareMoment_eq x K valid]
  apply congrArg (fun s : Tensor R0 => Tuple.cons s .nil)
  funext o
  change (∑ u : Coord [1,e+1,e+1], ∑ v : Coord [1,e+1,e+1],
      ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    ((x u).re * (x v).re + (x u).im * (x v).im) *
      (intMoment K.r₁ K.r₂ ((u 1).val+(v 1).val+1 : ℤ) *
        intMoment K.z₁ K.z₂ ((u 2).val+(v 2).val : ℤ))) = _
  simp_rw [sum_scalar, sum_cons (a := 1), Fin.sum_univ_one, sumMatrix]
  unfold squareMoment coeff
  simp_rw [Fintype.sum_prod_type]
  simp only [← Int.natCast_add, ← Int.natCast_one, intMoment_eq]
  rfl

end
end AlpogeBuckmaster.Translation.PairSurrogate.Native
