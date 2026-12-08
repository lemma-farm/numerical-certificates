import Translation.EnergyLeafMoments
import Translation.RowGram

namespace AlpogeBuckmaster.Translation.AssemblyRows
open Breakdown.CertCell Breakdown.CellCert.CellAnalysis Breakdown.CellCert.CellEnergy
open MeasureTheory Polynomial Matrix
open EnergyLeaf
noncomputable section

abbrev ProjectionPower (d : ℕ) := Fin (d+1) × Fin (d+1)

def projectionMonomial {d : ℕ} (a : ProjectionPower d) (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) ^ a.1.val * (p.2 : ℂ) ^ a.2.val

def projectionPoly {d : ℕ} (c : ProjectionPower d → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑ a, c a * projectionMonomial a p

theorem projectionPoly_mem {d : ℕ} (c : ProjectionPower d → ℂ) :
    projectionPoly c ∈ polyFn d d := by
  use fun i j => c (i, j)
  intro p
  simp [projectionPoly, projectionMonomial, Fintype.sum_prod_type, mul_assoc]

theorem exists_projectionPoly {d : ℕ} {P : ℝ × ℝ → ℂ} (h : P ∈ polyFn d d) :
    ∃ c : ProjectionPower d → ℂ, P = projectionPoly c := by
  obtain ⟨c, hc⟩ := h
  use fun a => c a.1 a.2
  funext p
  simpa [projectionPoly, projectionMonomial, Fintype.sum_prod_type, mul_assoc] using hc p

/-- Finite monomial moments of the Gram matrix for the paper’s weighted projection. -/
def projectionGram (K : CellBox) (d : ℕ) : Matrix (ProjectionPower d) (ProjectionPower d) ℂ :=
  fun a b => rectMoment K (lineWeightPoly K * (X : Polynomial ℝ) ^ (a.1.val+b.1.val))
    ((X : Polynomial ℝ) ^ (a.2.val+b.2.val))

def projectionLoad (K : CellBox) (P : CellPoly) (d : ℕ) (a : ProjectionPower d) : ℂ :=
  ∑ i : Fin (P.deg+1), ∑ j : Fin (P.deg+1), P.coef i j *
    (rectMoment K (lineWeightPoly K * X ^ a.1.val * refRPoly K ^ i.val)
      (X ^ a.2.val * refZPoly K ^ j.val) : ℝ)

theorem projectionGram_eq (K : CellBox) (hK : IsCellBox K) (d : ℕ) (a b : ProjectionPower d) :
    projectionGram K d a b = K.pairOn K.lineWeightFn (projectionMonomial b) (projectionMonomial a) := by
  unfold projectionGram CellBox.pairOn CellBox.lineWeightFn
  rw [← rectIntegral_eval_mul hK, rectIntegral, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with p
  simp only [projectionMonomial, eval_mul, eval_pow, eval_X, lineWeightPoly_eval,
    Complex.ofReal_mul, Complex.ofReal_pow, map_mul, map_pow, Complex.conj_ofReal, pow_add]
  ring

private theorem continuous_reference (K : CellBox) : Continuous (fun p : ℝ × ℝ => K.refR p.1)
    ∧ Continuous (fun p : ℝ × ℝ => K.refZ p.2) := by
  constructor <;> simp only [CellBox.refR, CellBox.refZ] <;> fun_prop

theorem projectionLoad_eq (K : CellBox) (hK : IsCellBox K) (P : CellPoly) (d : ℕ) (a : ProjectionPower d) :
    projectionLoad K P d a = K.pairOn K.lineWeightFn (P.eval K) (projectionMonomial a) := by
  let f (i j : Fin (P.deg+1)) (p : ℝ × ℝ) : ℝ :=
    K.lineWeight p.1 * p.1 ^ a.1.val * K.refR p.1 ^ i.val *
      (p.2 ^ a.2.val * K.refZ p.2 ^ j.val)
  have fc i j : Continuous (f i j) := by
    have hr := (continuous_reference K).1
    have hz := (continuous_reference K).2
    have hw : Continuous (fun p : ℝ × ℝ => K.lineWeight p.1) := by
      by_cases h : K.r₁ = 0 <;> simp only [CellBox.lineWeight, h, ite_true, ite_false] <;> fun_prop
    unfold f
    fun_prop
  let g (i j : Fin (P.deg+1)) (p : ℝ × ℝ) : ℂ := P.coef i j * (f i j p : ℂ)
  have gc i j : Continuous (g i j) := by
    have h := fc i j
    unfold g
    fun_prop
  have point (p : ℝ × ℝ) : (K.lineWeightFn p : ℂ) * P.eval K p * starRingEnd ℂ (projectionMonomial a p)
      = ∑ i : Fin (P.deg+1), ∑ j : Fin (P.deg+1), g i j p := by
    simp only [CellPoly.eval, projectionMonomial, CellBox.lineWeightFn, Finset.sum_mul,
      Finset.mul_sum, map_mul, map_pow, Complex.conj_ofReal, g, f, Complex.ofReal_mul,
      Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  unfold CellBox.pairOn
  simp_rw [point]
  have integ {ι : Type} [Fintype ι] (g : ι → ℝ × ℝ → ℂ) (hc : ∀ i, Continuous (g i)) :
      (∫ x in K.rect, ∑ i, g i x) = ∑ i, ∫ x in K.rect, g i x :=
    integral_finsetSum _ fun i _ =>
      (hc i).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [integ _ (fun i => continuous_finsetSum _ fun j _ => gc i j)]
  simp_rw [integ _ (gc _)]
  unfold projectionLoad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [g]
  rw [integral_const_mul, integral_complex_ofReal]
  congr 2
  rw [← rectIntegral_eval_mul hK, rectIntegral]
  congr 1
  funext p
  simp [f, eval_mul, eval_pow]

end
end AlpogeBuckmaster.Translation.AssemblyRows
