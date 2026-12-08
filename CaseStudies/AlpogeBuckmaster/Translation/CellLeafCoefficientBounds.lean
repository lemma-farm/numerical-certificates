import Translation.CellLeafValues
import Translation.CoefficientEnclosureDerivatives

namespace AlpogeBuckmaster.Translation.CellLeaf
open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.CellCalculus
open Breakdown.CellCert.CellAnalysis
noncomputable section

private theorem pair_mono {a b : ModeCoefficients} (h : CoefficientEnclosure.CoefficientsLE a b)
    (S : Fin 3 → Fin 3 → ℂ) (V : Fin 3 → ℂ) : coefPairValue a S V ≤ coefPairValue b S V := by
  obtain ⟨_, _, hc, hs, hv⟩ := h
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (by unfold curlSq; positivity))
    (mul_le_mul_of_nonneg_right hs (by unfold sumSq; positivity)))
    (mul_le_mul_of_nonneg_right hv (by unfold vecSq; positivity))

attribute [local irreducible] floorSigns margins CellLeafBounds.matrix CellLeafBounds.pointwise allPositive

/-- A certified lower estimate for each of the five physical coefficients is sufficient
for both the scalar floors and the matrix inequality, including on cell faces. -/
theorem Checks.mono {s : Layout P n} {w : Tensor P} {K : Fin n} {box : CellBox}
    {a b : CellMesh.Key → ℝ × ℝ → ModeCoefficients} {ch : ModeCharges}
    (h : Checks s w K box a ch)
    (le : ∀ i ∈ (s.mesh.cells K).resolved, ∀ p ∈ box.rect,
      CoefficientEnclosure.CoefficientsLE (a i p) (b i p)) : Checks s w K box b ch := by
  refine ⟨h.floors, ?_, h.coefficients, ?_, h.pointwise⟩
  · intro i hi p hp
    have hc := le i hi p hp
    have m := (margins_iff (decode s w K) i (a i p) ch p).mp (h.bounds i hi p hp)
    exact (margins_iff (decode s w K) i (b i p) ch p).mpr
      ⟨m.1.trans hc.1, m.2.1.trans hc.2.1, m.2.2⟩
  · intro i hi p hp S V
    have m := (CellLeafBounds.matrix_iff (decode s w K) i p (a i p) S V).mp (h.matrix i hi p hp S V)
    exact (CellLeafBounds.matrix_iff (decode s w K) i p (b i p) S V).mpr
      (m.trans (sub_le_sub_right (pair_mono (le i hi p hp) S V) _))

end
end AlpogeBuckmaster.Translation.CellLeaf
