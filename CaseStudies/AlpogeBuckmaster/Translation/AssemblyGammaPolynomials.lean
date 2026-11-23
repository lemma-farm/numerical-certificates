import Translation.EnergyLeafMoments
import Translation.AssemblyEliminationMatrices
import Mathlib.Algebra.MvPolynomial.Eval

namespace AlpogeBuckmaster.Translation.AssemblyGamma
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis
open Breakdown.CellCert.CellFormula
open Breakdown.CellCert.CellEnergy (basisFn)
open MvPolynomial MeasureTheory Matrix
noncomputable section

abbrev Poly := MvPolynomial (Fin 2) ℂ

def atPoint (p : ℝ × ℝ) : Poly →+* ℂ := MvPolynomial.eval ![(p.1 : ℂ), (p.2 : ℂ)]

def monomial (j l : ℕ) : Poly := X 0 ^ j * X 1 ^ l

def physical (c : AssemblyElimination.Coeff d) : Poly :=
  ∑ j, ∑ l, C (c j l) * monomial j.val l.val

@[simp] theorem monomial_at (j l : ℕ) (p : ℝ × ℝ) :
    atPoint p (monomial j l) = (p.1 : ℂ) ^ j * (p.2 : ℂ) ^ l := by
  simp [monomial, atPoint]

@[simp] theorem physical_at (c : AssemblyElimination.Coeff d) (p : ℝ × ℝ) :
    atPoint p (physical c) = ∑ j, ∑ l, c j l * (p.1 : ℂ)^j.val * (p.2 : ℂ)^l.val := by
  simp [physical, atPoint, monomial, mul_assoc]

theorem physical_mem (c : AssemblyElimination.Coeff d) :
    (fun p => atPoint p (physical c)) ∈ polyFn d d :=
  ⟨c, physical_at c⟩

private def ref (i : Fin 2) (a b : ℝ) : Poly :=
  (C 2 * X i - C (a : ℂ) - C (b : ℂ)) * C (((b - a)⁻¹ : ℝ) : ℂ)

def reference (box : CellBox) (c : AssemblyElimination.Coeff d) : Poly :=
  ∑ j, ∑ l, C (c j l) * ref 0 box.r₁ box.r₂ ^ j.val * ref 1 box.z₁ box.z₂ ^ l.val

@[simp] theorem reference_at (box : CellBox) (c : AssemblyElimination.Coeff d) (p : ℝ × ℝ) :
    atPoint p (reference box c) = AssemblyElimination.eval box c p := by
  simp [reference, ref, atPoint, AssemblyElimination.eval, CellBox.refR, CellBox.refZ, div_eq_mul_inv]

def fromBasis (B : CellBases) (j l : ℕ) : Poly :=
  ∑ i ∈ Finset.range (j+1), ∑ k ∈ Finset.range (l+1),
    C ((B.radialCoef j i * B.heightCoef l k : ℝ) : ℂ) * monomial i k

@[simp] theorem fromBasis_at (B : CellBases) (j l : ℕ) (p : ℝ × ℝ) :
    atPoint p (fromBasis B j l) = (basisFn B j l p : ℂ) := by
  simp only [fromBasis, map_sum, map_mul, monomial_at, (show ∀ a, atPoint p (C a) = a from fun _ => eval_C _),
    basisFn, CellBases.radialPoly, CellBases.heightPoly, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sum, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem eval_expand (P : Poly) (p : ℝ × ℝ) :
    atPoint p P =
      ∑ e ∈ P.support, P.coeff e * (p.1 : ℂ) ^ e 0 * (p.2 : ℂ) ^ e 1 := by
  simp [atPoint, MvPolynomial.eval_eq', Fin.prod_univ_two, mul_assoc]

@[fun_prop] theorem continuous_atPoint (P : Poly) : Continuous (fun p => atPoint p P) := by
  simp_rw [eval_expand]
  fun_prop

/-- Exact integral of the physical monomials on the cell. -/
def moment (box : CellBox) (P : Poly) : ℂ :=
  ∑ e ∈ P.support, P.coeff e *
    ((EnergyLeaf.powerMoment box.r₁ box.r₂ (e 0) * EnergyLeaf.powerMoment box.z₁ box.z₂ (e 1) : ℝ) : ℂ)

theorem moment_eq (box : CellBox) (valid : IsCellBox box) (P : Poly) :
    moment box P = ∫ p in box.rect, atPoint p P := by
  simp_rw [eval_expand]
  exact (EnergyLeaf.integral_rect_monomial_sum valid P.support P.coeff (fun e => e 0) (fun e => e 1)).symm

def conjugate : Poly →+* Poly := MvPolynomial.map (starRingEnd ℂ)

@[simp] theorem conjugate_at (p : ℝ × ℝ) (P : Poly) :
    atPoint p (conjugate P) = starRingEnd ℂ (atPoint p P) := by
  unfold atPoint conjugate
  rw [MvPolynomial.map_eval]
  have h : (starRingEnd ℂ) ∘ ![(p.1 : ℂ), (p.2 : ℂ)] = ![(p.1 : ℂ), (p.2 : ℂ)] := by
    funext i
    fin_cases i <;> simp
  rw [h]

def lineWeight (box : CellBox) : Poly := if box.r₁ = 0 then X 0 else 1

@[simp] theorem lineWeight_at (box : CellBox) (p : ℝ × ℝ) :
    atPoint p (lineWeight box) = (box.lineWeight p.1 : ℂ) := by
  by_cases h : box.r₁ = 0 <;> simp [lineWeight, CellBox.lineWeight, atPoint, h]

def finitePair (box : CellBox) (w P Q : Poly) : ℂ :=
  moment box (w * P * conjugate Q)

theorem finitePair_eq (box : CellBox) (valid : IsCellBox box) (w P Q : Poly) :
    finitePair box w P Q = ∫ p in box.rect,
      atPoint p w * atPoint p P * starRingEnd ℂ (atPoint p Q) := by
  rw [finitePair, moment_eq box valid]
  simp

def polyLinear {V : Type} [Fintype V] (F : V → Poly) (x : V → ℂ) : Poly :=
  ∑ v, C (x v) * F v

@[simp] theorem polyLinear_at {V : Type} [Fintype V] (F : V → Poly) (x : V → ℂ) (p : ℝ × ℝ) :
    atPoint p (polyLinear F x) = ∑ v, x v * atPoint p (F v) := by
  simp [polyLinear, atPoint]

theorem integral_polys {ι : Type} (box : CellBox) (s : Finset ι) (P : ι → Poly) :
    (∫ p in box.rect, ∑ i ∈ s, atPoint p (P i)) = ∑ i ∈ s, ∫ p in box.rect, atPoint p (P i) :=
  integral_finsetSum _ fun i _ =>
    (continuous_atPoint (P i)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

private theorem moment_scale (box : CellBox) (valid : IsCellBox box) (a : ℂ) (P : Poly) :
    moment box (C a * P) = a * moment box P := by
  rw [moment_eq _ valid, moment_eq _ valid]
  simp_rw [map_mul, show ∀ p, atPoint p (C a) = a from fun _ => eval_C _]
  exact integral_const_mul a _

private theorem moment_sum {ι : Type} (box : CellBox) (valid : IsCellBox box) (s : Finset ι) (P : ι → Poly) :
    moment box (∑ i ∈ s, P i) = ∑ i ∈ s, moment box (P i) := by
  simp_rw [moment_eq _ valid, map_sum]
  exact integral_polys box s P

theorem finitePair_sub_left (box : CellBox) (valid : IsCellBox box) (w P Q T : Poly) :
    finitePair box w (P - Q) T = finitePair box w P T - finitePair box w Q T := by
  simp only [finitePair]
  simp_rw [moment_eq _ valid]
  have h (p : ℝ × ℝ) : atPoint p (w * (P - Q) * conjugate T) =
      atPoint p (w * P * conjugate T) - atPoint p (w * Q * conjugate T) := by
    simp only [map_mul, map_sub]
    ring
  simp_rw [h]
  exact integral_sub
    ((continuous_atPoint _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    ((continuous_atPoint _).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))

theorem finitePair_self_real (box : CellBox) (valid : IsCellBox box)
    (w P : Poly) (weight : ℝ × ℝ → ℝ) (h : ∀ p, atPoint p w = (weight p : ℂ)) :
    (finitePair box w P P).re = box.normSqOn weight (fun p => atPoint p P) := by
  rw [finitePair_eq _ valid]
  have e (p : ℝ × ℝ) : atPoint p w * atPoint p P * (starRingEnd ℂ) (atPoint p P) =
      ((weight p * ‖atPoint p P‖ ^ 2 : ℝ) : ℂ) := by
    rw [h, Complex.sq_norm, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    ring
  simp_rw [e, integral_complex_ofReal, Complex.ofReal_re]
  rfl

theorem finitePair_linear_left {V : Type} [Fintype V] (box : CellBox) (valid : IsCellBox box)
    (w Q : Poly) (F : V → Poly) (x : V → ℂ) :
    finitePair box w (polyLinear F x) Q = ∑ v, x v * finitePair box w (F v) Q := by
  unfold finitePair polyLinear
  simp only [Finset.mul_sum, Finset.sum_mul, moment_sum box valid]
  apply Finset.sum_congr rfl
  intro v _
  rw [show w * (C (x v) * F v) * conjugate Q = C (x v) * (w * F v * conjugate Q) by ring,
    moment_scale box valid]

theorem finitePair_linear_right {V : Type} [Fintype V] (box : CellBox) (valid : IsCellBox box)
    (w P : Poly) (F : V → Poly) (x : V → ℂ) :
    finitePair box w P (polyLinear F x) = ∑ v, starRingEnd ℂ (x v) * finitePair box w P (F v) := by
  unfold finitePair polyLinear
  simp only [map_sum, map_mul, conjugate, MvPolynomial.map_C, Finset.mul_sum, moment_sum box valid]
  apply Finset.sum_congr rfl
  intro v _
  rw [show w * P * (C (starRingEnd ℂ (x v)) * MvPolynomial.map (starRingEnd ℂ) (F v)) =
    C (starRingEnd ℂ (x v)) * (w * P * MvPolynomial.map (starRingEnd ℂ) (F v)) by ring,
    moment_scale box valid]

/-- The row index denotes the conjugated argument of the pairing. -/
def finiteGram {V : Type} (box : CellBox) (w : Poly) (F G : V → Poly) : Matrix V V ℂ :=
  fun i j => finitePair box w (F j) (G i)

theorem finiteGram_value {V : Type} [Fintype V] (box : CellBox) (valid : IsCellBox box)
    (w : Poly) (F G : V → Poly) (x : V → ℂ) :
    quadFormValue (finiteGram box w F G) x =
      (finitePair box w (polyLinear F x) (polyLinear G x)).re := by
  rw [finitePair_linear_right _ valid]
  simp_rw [finitePair_linear_left _ valid]
  simp [quadFormValue, finiteGram, Pi.star_apply, dotProduct, mulVec, mul_comm]

/-- Sum of weighted pairings over a finite family of field components. -/
def vectorGram {V J : Type} [Fintype J] (box : CellBox) (w : Poly) (F G : J → V → Poly) :
    Matrix V V ℂ :=
  ∑ i, finiteGram box w (F i) (G i)

theorem vectorGram_value {V J : Type} [Fintype V] [Fintype J] (box : CellBox)
    (valid : IsCellBox box) (w : Poly) (F G : J → V → Poly) (x : V → ℂ)
    (weight : ℝ × ℝ → ℝ) (h : ∀ p, atPoint p w = (weight p : ℂ)) :
    quadFormValue (vectorGram box w F G) x = ∫ p in box.rect, weight p *
      (∑ i, atPoint p (polyLinear (F i) x) * starRingEnd ℂ (atPoint p (polyLinear (G i) x))).re := by
  let P i := w * polyLinear (F i) x * conjugate (polyLinear (G i) x)
  have cont : Continuous (fun p => ∑ i, atPoint p (P i)) :=
    continuous_finsetSum _ fun i _ => continuous_atPoint (P i)
  have integ : IntegrableOn (fun p => ∑ i, atPoint p (P i)) box.rect :=
    cont.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc : IsCompact box.rect)
  unfold vectorGram
  rw [AssemblyElimination.form_sum]
  simp_rw [finiteGram_value _ valid, finitePair, moment_eq _ valid]
  rw [← Complex.re_sum]
  change (∑ i, ∫ p in box.rect, atPoint p (P i)).re = _
  rw [← integral_polys box Finset.univ P]
  calc
    _ = ∫ p in box.rect, (∑ i, atPoint p (P i)).re := (integral_re integ).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with p
      simp only [P, map_mul, conjugate_at, h]
      simp_rw [mul_assoc, ← Finset.mul_sum]
      simp [Complex.mul_re]

theorem vectorNormGram_value {V J : Type} [Fintype V] [Fintype J] (box : CellBox)
    (valid : IsCellBox box) (w : Poly) (F : J → V → Poly) (x : V → ℂ)
    (weight : ℝ × ℝ → ℝ) (h : ∀ p, atPoint p w = (weight p : ℂ)) :
    quadFormValue (vectorGram box w F F) x = ∫ p in box.rect, weight p *
      ∑ i, ‖atPoint p (polyLinear (F i) x)‖ ^ 2 := by
  rw [vectorGram_value _ valid _ _ _ _ _ h]
  apply integral_congr_ae
  filter_upwards with p
  rw [Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]


end
end AlpogeBuckmaster.Translation.AssemblyGamma
