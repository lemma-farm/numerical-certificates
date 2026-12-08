import Translation.CertificateScalarsLocal

namespace AlpogeBuckmaster.Translation.AdjointDefect

open NumericalCertificates Breakdown Breakdown.AdjointDefect Breakdown.CertReduction

/-- The field enclosure bounds a sum of nonnegative charges. -/
theorem allowance_nonneg {d : ExtendedCertificateData k} {j : Fin k} {r : AdjointDefectEntry k}
    (radii : ∀ i ∈ d.adjointSet, 0 ≤ d.radius i) (h : AdjointDefectBounded d j r) :
    0 ≤ d.adjointDefect j := by
  classical
  have hcoord (i : Fin k) : 0 ≤ r.coordBound i := by
    by_cases hi : i ∈ d.adjointSet
    · exact (radii i hi).trans (h.coordBound_adjoint i hi)
    · obtain ⟨hscale, hi⟩ := h.coordBound_stiff i (Finset.mem_compl.mpr hi)
      exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hi) (abs_pos.mpr hscale)
  have htime : 0 ≤ r.timeDual := by
    obtain ⟨_, _, _, _, _, first, second, ht⟩ := h.time_dual
    exact (add_nonneg first.1 second.1).trans ht
  have hcoef : 0 ≤ r.pinCoefNorm := (Real.sqrt_nonneg _).trans h.pinCoef_norm
  have hfit : 0 ≤ ∑ i ∈ r.fittedSet, r.coordBound i * potentialDefect d.weight (r.fittedNumbers i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hcoord i) (Real.sqrt_nonneg _)
  have hrate : 0 ≤ ∑ i ∈ r.fittedSetᶜ, |r.periodRate i| * r.coordBound i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hcoord i)
  apply le_trans _ h.total
  unfold AdjointDefectEntry.defectSum AdjointDefectEntry.pinCharge
  refine add_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) hfit) ?_) ?_
  · exact div_nonneg (add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (add_nonneg h.freeValue_nonneg h.freeDual_nonneg))
      (mul_nonneg hrate htime)) (Real.sqrt_nonneg _)
  · exact add_nonneg h.pinError_nonneg
      (div_nonneg (mul_nonneg hcoef h.pinRound_nonneg) (Real.sqrt_nonneg _))

/-- The checked quadratic coefficient and size imply a nonnegative allowance. -/
theorem quadratic_allowance_nonneg {d : ExtendedCertificateData k} {r : AdjointQuadNumbers k}
    (weight : 0 ≤ d.weight) (h : AdjointQuadraticBounded d r) (j : Fin k) (hj : j ∈ d.adjointSet) :
    0 ≤ d.adjointQuad j := by
  have coeff : 0 ≤ adjointQuadCoeff d.weight (r.cubicForm j) := by
    unfold adjointQuadCoeff supBoundFactor
    split <;> positivity
  exact (mul_nonneg coeff (h.sizeNum_nonneg j hj)).trans (h.coeff_le j hj)

/-- The scalar adjoint sign tests follow from the actual three enclosures. -/
theorem signs_of_bounds (d : ExtendedCertificateData k) (r : Fin k → AdjointDefectEntry k)
    (Q : AdjointQuadNumbers k) (weight : 0 ≤ d.weight)
    (radii : ∀ i ∈ d.adjointSet, 0 ≤ d.radius i)
    (l2 : ∀ j ∈ d.adjointSet, 0 ≤ d.adjointL2 j)
    (quadratic : AdjointQuadraticBounded d Q)
    (defect : ∀ j ∈ d.adjointSet, AdjointDefectBounded d j (r j)) :
    ∀ j ∈ d.adjointSet, ∀ ε > 0, allPositive [[], [], []]
      (CertificateScalars.adjointSigns.eval (CertificateScalars.adjointSignsArgs d j ε)) :=
  fun j hj => (CertificateScalars.adjointSigns_iff d j).2
    ⟨l2 j hj, allowance_nonneg radii (defect j hj), quadratic_allowance_nonneg weight quadratic j hj⟩

end AlpogeBuckmaster.Translation.AdjointDefect
