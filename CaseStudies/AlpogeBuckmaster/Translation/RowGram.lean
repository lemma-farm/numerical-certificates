import Translation.CellPolynomials
import Auxiliary.RowGram
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace AlpogeBuckmaster.Translation.CellPolynomials
open NumericalCertificates MeasureTheory Breakdown.CertCell Breakdown.CellCert.CellAnalysis
noncomputable section

private def basis (K : CellBox) (i j : ℕ) (x : ℝ × ℝ) : ℂ :=
  (K.refR x.1 : ℂ)^i * (K.refZ x.2 : ℂ)^j

@[local fun_prop] private theorem basisContinuous (K : CellBox) (i j : ℕ) : Continuous (basis K i j) := by
  unfold basis CellBox.refR CellBox.refZ
  fun_prop

private def term (P : CellPoly) (K : CellBox) (ij : Fin (P.deg+1) × Fin (P.deg+1)) (x : ℝ × ℝ) :=
  P.coef ij.1 ij.2 * basis K ij.1 ij.2 x

private theorem expand_eval (P : CellPoly) (K : CellBox) (x : ℝ × ℝ) :
    P.eval K x = ∑ ij, term P K ij x := by
  rw [Fintype.sum_prod_type]
  simp [CellPoly.eval,term,basis,mul_assoc]

/-- Weight of two monomials, using the DSL moment tables on the given physical cell.
The common degree only accommodates the two input degrees; no padding is read. -/
def gramWeight (K : CellBox) {d e : ℕ} (u : Fin (d+1) × Fin (d+1)) (v : Fin (e+1) × Fin (e+1)) : ℝ :=
  let i := u.1.castLE (show d+1 ≤ d+e+1 by omega)
  let j := v.1.castLE (show e+1 ≤ d+e+1 by omega)
  let k := u.2.castLE (show d+1 ≤ d+e+1 by omega)
  let l := v.2.castLE (show e+1 ≤ d+e+1 by omega)
  (radialMoments (d+e) .here (.next .here)).eval (endpoints K.r₁ K.r₂) (pairCoord i j) *
    (verticalMoments (d+e) .here (.next .here)).eval (endpoints K.z₁ K.z₂) (pairCoord k l)

private theorem integral_terms (P Q : CellPoly) (K : CellBox) (hK : IsCellBox K) (u v) :
    (∫ x in K.rect, (x.1 : ℂ) * (term P K u x * starRingEnd ℂ (term Q K v x))) =
      (P.coef u.1 u.2 * starRingEnd ℂ (Q.coef v.1 v.2)) * gramWeight K u v := by
  let f (x : ℝ × ℝ) := x.1 * K.refR x.1 ^ (u.1.val+v.1.val) * K.refZ x.2 ^ (u.2.val+v.2.val)
  have m : gramWeight K u v = ∫ x in K.rect, f x :=
    cellBox_moment K hK (dr := P.deg+Q.deg) (dz := P.deg+Q.deg)
      (u.1.castLE (by omega)) (v.1.castLE (by omega)) (u.2.castLE (by omega)) (v.2.castLE (by omega))
  have point (x : ℝ × ℝ) : (x.1 : ℂ) * (term P K u x * starRingEnd ℂ (term Q K v x)) =
      (P.coef u.1 u.2 * starRingEnd ℂ (Q.coef v.1 v.2)) * (f x : ℂ) := by
    simp [term,basis,f,pow_add]
    ring
  simp_rw [point]
  rw [integral_const_mul, integral_complex_ofReal, m]

private theorem integral_sum (K : CellBox) {ι : Type} [Fintype ι] (g : ι → ℝ × ℝ → ℂ)
    (hg : ∀ i, Continuous (g i)) :
    (∫ x in K.rect, ∑ i, g i x) = ∑ i, ∫ x in K.rect, g i x :=
  integral_finsetSum _ fun i _ => (hg i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

def polynomialPairing (K : CellBox) (P Q : CellPoly) : ℂ :=
  ∑ u, ∑ v, (P.coef u.1 u.2 * starRingEnd ℂ (Q.coef v.1 v.2)) * gramWeight K u v

theorem polynomialPairing_eq (K : CellBox) (hK : IsCellBox K) (P Q : CellPoly) :
    polynomialPairing K P Q = ∫ x in K.rect, (x.1 : ℂ) * (P.eval K x * starRingEnd ℂ (Q.eval K x)) := by
  let g u v (x : ℝ × ℝ) := (x.1 : ℂ) * (term P K u x * starRingEnd ℂ (term Q K v x))
  have cont u v : Continuous (g u v) := by
    dsimp [g,term]
    fun_prop
  have expand (x : ℝ × ℝ) : (x.1 : ℂ) * (P.eval K x * starRingEnd ℂ (Q.eval K x)) = ∑ u, ∑ v, g u v x := by
    simp only [expand_eval, map_sum, Finset.sum_mul, Finset.mul_sum, g]
    rw [Finset.sum_comm]
  simp_rw [expand]
  rw [integral_sum K (fun u x => ∑ v, g u v x) (fun u => continuous_finsetSum _ fun v _ => cont u v)]
  simp_rw [integral_sum K _ (cont _)]
  simp [g,integral_terms P Q K hK,polynomialPairing]

/-- One component of a test field read from the table used by the DSL. -/
def tablePoly {n d : ℕ} (a : Tensor ⟨.complex,[n,3,d+1,d+1]⟩) (i : Fin n) (c : Fin 3) : CellPoly :=
  ⟨d, fun p q => a (coeffCoord i c p q)⟩

/-- Entrywise equality between the DSL contraction and the paper's weighted
integral for the fields read from its coefficient tensor. -/
theorem gram_eval_integral (a : Tensor ⟨.complex,[n,3,d+1,d+1]⟩) (K : CellBox) (hK : IsCellBox K)
    (i j : Fin n) :
    ((testBlockMatrix n d d).eval (.cons a (.cons (fun _ => K.r₁) (.cons (fun _ => K.r₂)
      (.cons (fun _ => K.z₁) (.cons (fun _ => K.z₂) .nil)))))).get .here (pairCoord i j) =
    ∫ x in K.rect, (x.1 : ℂ) * ∑ c : Fin 3,
      (tablePoly a j c).eval K x * starRingEnd ℂ ((tablePoly a i c).eval K x) := by
  rw [gram_eval]
  simp_rw [Finset.mul_sum]
  rw [integral_sum K _ (by intro c; simp only [CellPoly.eval,CellBox.refR,CellBox.refZ]; fun_prop)]
  simp_rw [← polynomialPairing_eq K hK]
  unfold polynomialPairing
  simp_rw [Fintype.sum_prod_type]
  rfl

/-- The authors' entire complex Gram matrix is determined by finite coefficient
contractions, with the column test unconjugated and the row test conjugated. -/
theorem testBlockMatrix_entry (R : RowValues n m) (box : Fin n → CellBox) (b : Fin n)
    (hb : IsCellBox (box b)) (label : ℤ × ℤ) (i j : Fin (R.testCount b label)) :
    R.testBlockMatrix box b label i j = ∑ c : Fin 3,
      polynomialPairing (box b) (R.testField b label j c) (R.testField b label i c) := by
  unfold RowValues.testBlockMatrix
  simp_rw [Finset.mul_sum, polynomialPairing_eq _ hb]
  apply integral_sum
  intro c
  simp only [CellPoly.eval,CellBox.refR,CellBox.refZ]
  fun_prop

/-- Hermitian symmetry needs no separate numerical test for the decoded Gram matrix. -/
theorem testBlockMatrix_hermitian (R : RowValues n m) (box : Fin n → CellBox) (b : Fin n)
    (label : ℤ × ℤ) : (R.testBlockMatrix box b label).IsHermitian := by
  ext i j
  change starRingEnd ℂ (∫ x in (box b).rect, _) = ∫ x in (box b).rect, _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  simp [map_sum,mul_comm]


end
end AlpogeBuckmaster.Translation.CellPolynomials
