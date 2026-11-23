import PaperDefinitions

namespace AlpogeBuckmaster.Translation.EnergyLeaf

open MeasureTheory Polynomial
open Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy

noncomputable section

/-- The physical monomial moment between the endpoints of a cell edge. -/
def powerMoment (a b : ℝ) (n : ℕ) : ℝ :=
  (b ^ (n + 1) - a ^ (n + 1)) / (n + 1)

theorem integral_Icc_pow {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    (∫ x in Set.Icc a b, x ^ n) = powerMoment a b n := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab, integral_pow]
  simp [powerMoment]

theorem integral_rect_monomial {K : CellBox} (hK : IsCellBox K) (a : ℂ) (m n : ℕ) :
    (∫ p in K.rect, a * (p.1 : ℂ) ^ m * (p.2 : ℂ) ^ n) =
      a * (↑(powerMoment K.r₁ K.r₂ m * powerMoment K.z₁ K.z₂ n) : ℂ) := by
  simp only [mul_assoc]
  rw [integral_const_mul, CellBox.rect, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => (x : ℂ) ^ m) (fun x : ℝ => (x : ℂ) ^ n)]
  simp only [← Complex.ofReal_pow, integral_complex_ofReal, integral_Icc_pow hK.r_order.2.le,
    integral_Icc_pow hK.z_order.2.le, Complex.ofReal_mul]

theorem integral_rect_monomial_sum {K : CellBox} {ι : Type*} (hK : IsCellBox K)
    (s : Finset ι) (a : ι → ℂ) (m n : ι → ℕ) :
    (∫ p in K.rect, ∑ i ∈ s, a i * (p.1 : ℂ) ^ m i * (p.2 : ℂ) ^ n i) =
      ∑ i ∈ s, a i * (↑(powerMoment K.r₁ K.r₂ (m i) * powerMoment K.z₁ K.z₂ (n i)) : ℂ) := by
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_rect_monomial hK (a i) (m i) (n i)
  · intro i _
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact Continuous.continuousOn (by fun_prop)

/-- Integrate a polynomial by its finitely many coefficients in physical coordinates. -/
def polyMoment (a b : ℝ) (P : Polynomial ℝ) : ℝ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * powerMoment a b j

theorem integral_Icc_eval {a b : ℝ} (hab : a ≤ b) (P : Polynomial ℝ) :
    (∫ x in Set.Icc a b, P.eval x) = polyMoment a b P := by
  simp_rw [Polynomial.eval_eq_sum_range]
  unfold polyMoment
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [integral_const_mul, integral_Icc_pow hab]
  · intro j _
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact Continuous.continuousOn (by fun_prop)

def rectMoment (K : CellBox) (R Z : Polynomial ℝ) : ℝ :=
  polyMoment K.r₁ K.r₂ R * polyMoment K.z₁ K.z₂ Z

theorem rectIntegral_eval_mul {K : CellBox} (hK : IsCellBox K) (R Z : Polynomial ℝ) :
    rectIntegral K (fun p => R.eval p.1 * Z.eval p.2) = rectMoment K R Z := by
  rw [rectIntegral, CellBox.rect, Measure.volume_eq_prod, setIntegral_prod_mul R.eval Z.eval,
    integral_Icc_eval hK.r_order.2.le, integral_Icc_eval hK.z_order.2.le, rectMoment]

/-- Complex coefficients use the same real monomial moments. -/
def complexPolyMoment (a b : ℝ) (P : Polynomial ℂ) : ℂ :=
  ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * (powerMoment a b j : ℂ)

theorem integral_Icc_complex_eval {a b : ℝ} (hab : a ≤ b) (P : Polynomial ℂ) :
    (∫ x in Set.Icc a b, P.eval (x : ℂ)) = complexPolyMoment a b P := by
  simp_rw [Polynomial.eval_eq_sum_range]
  unfold complexPolyMoment
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => by
      rw [integral_const_mul]
      simp only [← Complex.ofReal_pow, integral_complex_ofReal, integral_Icc_pow hab]
  · intro j _
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    exact Continuous.continuousOn (by fun_prop)

def complexRectMoment (K : CellBox) (R Z : Polynomial ℂ) : ℂ :=
  complexPolyMoment K.r₁ K.r₂ R * complexPolyMoment K.z₁ K.z₂ Z

theorem integral_rect_complex_eval_mul {K : CellBox} (hK : IsCellBox K)
    (R Z : Polynomial ℂ) :
    (∫ p in K.rect, R.eval (p.1 : ℂ) * Z.eval (p.2 : ℂ)) = complexRectMoment K R Z := by
  rw [CellBox.rect, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun x : ℝ => R.eval (x : ℂ)) (fun x : ℝ => Z.eval (x : ℂ)),
    integral_Icc_complex_eval hK.r_order.2.le, integral_Icc_complex_eval hK.z_order.2.le,
    complexRectMoment]

theorem radialSlope_eval_mul (R Z : Polynomial ℝ) (p : ℝ × ℝ) :
    radialSlope (fun x => R.eval x.1 * Z.eval x.2) p = R.derivative.eval p.1 * Z.eval p.2 :=
  ((R.hasDerivAt p.1).mul_const (Z.eval p.2)).deriv

theorem heightSlope_eval_mul (R Z : Polynomial ℝ) (p : ℝ × ℝ) :
    heightSlope (fun x => R.eval x.1 * Z.eval x.2) p = R.eval p.1 * Z.derivative.eval p.2 :=
  ((Z.hasDerivAt p.2).const_mul (R.eval p.1)).deriv

def radialPoly (B : CellBases) (j : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (j + 1), monomial i (B.radialCoef j i)

def heightPoly (B : CellBases) (l : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (l + 1), monomial i (B.heightCoef l i)

@[simp] theorem radialPoly_eval (B : CellBases) (j : ℕ) (r : ℝ) :
    (radialPoly B j).eval r = B.radialPoly j r := by
  simp [radialPoly, CellBases.radialPoly, eval_finsetSum]

@[simp] theorem heightPoly_eval (B : CellBases) (l : ℕ) (z : ℝ) :
    (heightPoly B l).eval z = B.heightPoly l z := by
  simp [heightPoly, CellBases.heightPoly, eval_finsetSum]

def lineWeightPoly (K : CellBox) : Polynomial ℝ :=
  if K.r₁ = 0 then X else 1

@[simp] theorem lineWeightPoly_eval (K : CellBox) (r : ℝ) :
    (lineWeightPoly K).eval r = K.lineWeight r := by
  unfold lineWeightPoly CellBox.lineWeight
  split <;> simp_all

def refRPoly (K : CellBox) : Polynomial ℝ :=
  (C 2 * X - C K.r₁ - C K.r₂) * C (K.r₂ - K.r₁)⁻¹

def refZPoly (K : CellBox) : Polynomial ℝ :=
  (C 2 * X - C K.z₁ - C K.z₂) * C (K.z₂ - K.z₁)⁻¹

@[simp] theorem refRPoly_eval (K : CellBox) (r : ℝ) : (refRPoly K).eval r = K.refR r := by
  simp [refRPoly, CellBox.refR, div_eq_mul_inv]

@[simp] theorem refZPoly_eval (K : CellBox) (z : ℝ) : (refZPoly K).eval z = K.refZ z := by
  simp [refZPoly, CellBox.refZ, div_eq_mul_inv]

end

end AlpogeBuckmaster.Translation.EnergyLeaf
