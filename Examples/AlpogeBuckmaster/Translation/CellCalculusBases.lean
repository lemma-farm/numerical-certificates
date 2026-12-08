import Auxiliary.CellCalculusBases

namespace AlpogeBuckmaster.Translation.CellCalculusLayout
open MeasureTheory Polynomial Breakdown.CellCert.Reduction Breakdown.CellCert.CellAnalysis
noncomputable section

abbrev cellBases := canonicalBases

/-- Face bases use the unweighted interval measure, including on horizontal
faces of an axis cell. -/
def intervalCoef (lo hi : ℝ) (n i : ℕ) : ℝ :=
  (orthoFamily (fun _ => 1) lo hi n).coeff i

private theorem unitWeight_spec (lo hi : ℝ) (h : lo < hi) :
    (∀ n, (orthoFamily (fun _ => 1) lo hi n).natDegree = n ∧ 0 < intervalCoef lo hi n n) ∧
      ∀ i j, polyPair (fun _ => 1) lo hi (orthoFamily (fun _ => 1) lo hi i)
        (orthoFamily (fun _ => 1) lo hi j) = if i = j then 1 else 0 :=
  orthoFamily_spec continuous_const h (fun _ _ => zero_lt_one)

theorem intervalCoef_leading (lo hi : ℝ) (h : lo < hi) (n : ℕ) :
    0 < intervalCoef lo hi n n :=
  ((unitWeight_spec lo hi h).1 n).2

theorem intervalCoef_orthonormal (lo hi : ℝ) (h : lo < hi) (i j : ℕ) :
    (∫ x in Set.Icc lo hi, (∑ d ∈ Finset.range (i+1), intervalCoef lo hi i d * x^d) *
      (∑ d ∈ Finset.range (j+1), intervalCoef lo hi j d * x^d)) = if i = j then 1 else 0 := by
  have spec := unitWeight_spec lo hi h
  simp only [intervalCoef, orthoFamily_eval (spec.1 i).1, orthoFamily_eval (spec.1 j).1]
  simpa only [polyPair, one_mul] using spec.2 i j

private theorem lineWeight_continuous (K : CellBox) : Continuous K.lineWeight := by
  by_cases h : K.r₁ = 0
  · have weight : K.lineWeight = id := by
      funext x
      simp only [CellBox.lineWeight, ite_eq_left h, id_eq]
    exact weight.symm ▸ continuous_id
  · have weight : K.lineWeight = fun _ => 1 := by
      funext x
      simp only [CellBox.lineWeight, ite_eq_right h]
    exact weight.symm ▸ continuous_const

private theorem lineWeight_positive (K : CellBox) (x : ℝ) (hx : x ∈ Set.Ioo K.r₁ K.r₂) :
    0 < K.lineWeight x := by
  by_cases h : K.r₁ = 0
  · simpa only [CellBox.lineWeight, ite_eq_left h] using (h ▸ hx.1 : 0 < x)
  · simp [CellBox.lineWeight, h]

/-- The volume basis is canonical for the decoded cell walls. Its radial
weight is r at the axis and 1 away from it. -/
theorem cellBases_valid (K : CellBox) (hK : IsCellBox K) : IsCellBases K (cellBases K) := by
  have radial := orthoFamily_spec (lineWeight_continuous K) hK.r_order.2 (lineWeight_positive K)
  refine ⟨fun j => (radial.1 j).2, intervalCoef_leading K.z₁ K.z₂ hK.z_order.2, ?_,
    intervalCoef_orthonormal K.z₁ K.z₂ hK.z_order.2⟩
  intro i j
  simp only [CellBases.radialPoly, canonicalBases, orthoFamily_eval (radial.1 i).1, orthoFamily_eval (radial.1 j).1]
  exact radial.2 i j

end
end AlpogeBuckmaster.Translation.CellCalculusLayout
