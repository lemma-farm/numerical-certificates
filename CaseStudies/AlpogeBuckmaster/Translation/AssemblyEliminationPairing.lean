import Translation.RowGram

namespace AlpogeBuckmaster.Translation.AssemblyElimination
open Breakdown.CertCell Assembly Breakdown.CellCert.CellAnalysis
open CellPolynomials MeasureTheory Matrix
noncomputable section

abbrev Field := ℝ × ℝ → ℂ

def cellPair (box : CellBox) (f g : Field) : ℂ :=
  ∫ p in box.rect, (p.1 : ℂ) * (f p * starRingEnd ℂ (g p))

theorem cellPair_eval (box : CellBox) (valid : IsCellBox box) (P Q : CellPoly) :
    cellPair box (P.eval box) (Q.eval box) = polynomialPairing box P Q :=
  (polynomialPairing_eq box valid P Q).symm

@[fun_prop] theorem cellPoly_continuous (P : CellPoly) (box : CellBox) : Continuous (P.eval box) := by
  unfold CellPoly.eval CellBox.refR CellBox.refZ
  fun_prop

theorem bounded_poly {D : CellLayerData k C nE nM} (K : Fin D.mesh.count) (P : CellPoly) :
    IsBoundedOnCell D K (P.eval (D.mesh.box K)) := by
  have hc := cellPoly_continuous P (D.mesh.box K)
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  exact (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc.continuousOn

def cellLinear {V : Type} [Fintype V] (F : V → Field) (x : V → ℂ) : Field :=
  fun p => ∑ d, x d * F d p

theorem cellLinear_continuous {V : Type} [Fintype V] {F : V → Field}
    (h : ∀ d, Continuous (F d)) (x : V → ℂ) : Continuous (cellLinear F x) := by
  exact continuous_finsetSum _ fun d _ => continuous_const.mul (h d)

theorem cellPair_linear_left {V : Type} [Fintype V] (box : CellBox) (F : V → Field) (g : Field)
    (hF : ∀ d, Continuous (F d)) (hg : Continuous g) (x : V → ℂ) :
    cellPair box (cellLinear F x) g = ∑ d, x d * cellPair box (F d) g := by
  unfold cellPair cellLinear
  have expand (p : ℝ × ℝ) : (p.1 : ℂ) * ((∑ d, x d * F d p) * starRingEnd ℂ (g p)) =
      ∑ d, x d * ((p.1 : ℂ) * (F d p * starRingEnd ℂ (g p))) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  simp_rw [expand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  · intro d _
    have hc : Continuous (fun p : ℝ × ℝ => x d * ((p.1 : ℂ) * (F d p * starRingEnd ℂ (g p)))) := by
      have hr : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ)) := by fun_prop
      exact continuous_const.mul (hr.mul ((hF d).mul (Complex.continuous_conj.comp hg)))
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

theorem cellPair_swap (box : CellBox) (f g : Field) :
    cellPair box f g = starRingEnd ℂ (cellPair box g f) := by
  unfold cellPair
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with p
  simp [mul_comm]

theorem cellPair_linear_right {V : Type} [Fintype V] (box : CellBox) (f : Field) (G : V → Field)
    (hf : Continuous f) (hG : ∀ d, Continuous (G d)) (x : V → ℂ) :
    cellPair box f (cellLinear G x) = ∑ d, starRingEnd ℂ (x d) * cellPair box f (G d) := by
  rw [cellPair_swap box f, cellPair_linear_left _ _ _ hG hf]
  simp only [map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro d _
  rw [← cellPair_swap]

theorem cellPair_quad {V : Type} [Fintype V] (box : CellBox) (F G : V → Field)
    (hF : ∀ d, Continuous (F d)) (hG : ∀ d, Continuous (G d)) (x : V → ℂ) :
    cellPair box (cellLinear F x) (cellLinear G x) =
      star x ⬝ᵥ ((fun i j => cellPair box (F j) (G i) : Matrix V V ℂ) *ᵥ x) := by
  rw [cellPair_linear_right _ _ _ (cellLinear_continuous hF x) hG]
  simp_rw [cellPair_linear_left _ _ _ hF (hG _)]
  simp [dotProduct, mulVec, Pi.star_apply, mul_comm]

theorem cellPair_real (box : CellBox) (f : Field) :
    (cellPair box f f).re = ∫ p in box.rect, p.1 * ‖f p‖ ^ 2 := by
  unfold cellPair
  have point (p : ℝ × ℝ) : (p.1 : ℂ) * (f p * starRingEnd ℂ (f p)) =
      ((p.1 * ‖f p‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp [mul_comm]
  simp_rw [point, integral_complex_ofReal, Complex.ofReal_re]

end
end AlpogeBuckmaster.Translation.AssemblyElimination
