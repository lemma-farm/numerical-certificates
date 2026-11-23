import Auxiliary.AdjointBounds

namespace AlpogeBuckmaster.Translation.Adjoint

open NumericalCertificates RealNode Breakdown CertReduction MeasureTheory
noncomputable section

/-- Use the model derivative at the test parameter and point. Each real
vector in the strain inequality can be supplied to the tensor map. -/
def frozenAt (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (q : Fin k → ℝ) (σ : ℝ) (y u : Space) (ε : ℝ) : Tuple Tensor [R0, R0, R0, R0] :=
  frozen.eval (frozenArguments d r (fderiv ℝ (d.model q σ) y) u ε)

private theorem frozenPositive_iff (v : Tuple Tensor [R0, R0, R0, R0]) :
    allPositive [[], [], [], []] v ↔
      (∀ o, 0 < v.get .here o) ∧ (∀ o, 0 < v.get (.next .here) o) ∧
      (∀ o, 0 < v.get (.next (.next .here)) o) ∧ (∀ o, 0 < v.get (.next (.next (.next .here))) o) := by
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v with | cons _ v =>
  cases v
  simp [allPositive, Tuple.get]

/-- Positive slack gives exactly the weak strain and scalar inequalities.
The cubic integral concerns the same model derivative as the pointwise test. -/
theorem frozenFormBounded_iff (d : ExtendedCertificateData k) (r : ModelFormNumbers)
    (h₀ : d.params.Nonempty) :
    FrozenFormBounded d r ↔
      (∀ q ∈ d.params, ∀ σ y u ε, 0 < ε → allPositive [[], [], [], []] (frozenAt d r q σ y u ε)) ∧
      (∀ q ∈ d.params, ∀ σ, (∫⁻ y, ENNReal.ofReal (‖fderiv ℝ (d.model q σ) y‖ ^ 3)) ≤
        ENNReal.ofReal (r.gradCubic ^ 3)) := by
  constructor
  · intro bounds
    refine ⟨?_, bounds.grad_cubic⟩
    intro q hq σ y u ε hε
    have strain := bounds.strain q hq σ y u
    simp only [frozenAt, frozenPositive_iff, frozen_strainSign_eval, frozen_cubicSign_eval,
      frozen_pointwise_eval, frozen_sum_eval]
    exact ⟨fun _ => add_pos_of_nonneg_of_pos bounds.strainLower_nonneg hε,
      fun _ => add_pos_of_nonneg_of_pos bounds.gradCubic_nonneg hε,
      fun _ => add_pos_of_nonneg_of_pos (by linarith only [strain]) hε,
      fun _ => add_pos_of_nonneg_of_pos (sub_nonneg.mpr bounds.sum_le) hε⟩
  · rintro ⟨checks, cubic⟩
    obtain ⟨q₀, hq₀⟩ := h₀
    have checked q hq σ y u ε hε := (frozenPositive_iff _).1 (checks q hq σ y u ε hε)
    let o : Coord [] := fun i => Fin.elim0 i
    refine ⟨?_, ?_, ?_, cubic, ?_⟩
    · apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa only [frozenAt, frozen_strainSign_eval] using (checked q₀ hq₀ 0 0 0 ε hε).1 o
    · apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa only [frozenAt, frozen_cubicSign_eval] using (checked q₀ hq₀ 0 0 0 ε hε).2.1 o
    · intro q hq σ y u
      have h : 0 ≤ inner ℝ (fderiv ℝ (d.model q σ) y u) u + r.strainLower * ‖u‖ ^ 2 := by
        apply (nonnegative_iff_positive_slack _).2
        intro ε hε
        simpa only [frozenAt, frozen_pointwise_eval] using (checked q hq σ y u ε hε).2.2.1 o
      linarith only [h]
    · apply sub_nonneg.mp
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa only [frozenAt, frozen_sum_eval] using (checked q₀ hq₀ 0 0 0 ε hε).2.2.2 o

private theorem quadraticPositive_iff (v : Tuple Tensor [Vec k, Vec k]) :
    allPositive [[k], [k]] v ↔
      (∀ i : Fin k, 0 < v.get .here (vecCoord i)) ∧
      (∀ i : Fin k, 0 < v.get (.next .here) (vecCoord i)) := by
  have coord (u : Coord [k]) : vecCoord (u 0) = u := by
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  cases v with | cons a tail =>
  cases tail with | cons b tail =>
  cases tail
  simp only [allPositive, Tuple.get, and_true]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨fun i => ha (vecCoord i), fun i => hb (vecCoord i)⟩
  · rintro ⟨ha, hb⟩
    exact ⟨fun u => (coord u) ▸ ha (u 0), fun u => (coord u) ▸ hb (u 0)⟩

/-- Only active rows contribute to the quadratic inequalities. The flag
selects the same integral power in the supplied size bound and the paper data. -/
theorem adjointQuadraticBounded_iff (d : ExtendedCertificateData k) (r : AdjointQuadNumbers k) :
    AdjointQuadraticBounded d r ↔
      (∀ ε, 0 < ε → allPositive [[k], [k]] ((quadratic k).eval (quadraticArguments d r ε))) ∧
      (∀ j ∈ d.adjointSet, ∀ q ∈ d.params, ∀ σ,
        AdjointSizeBound (r.cubicForm j) (d.adjoint j q σ) (r.sizeNum j)) := by
  constructor
  · intro bounds
    refine ⟨?_, bounds.size_bound⟩
    intro ε hε
    simp only [quadraticPositive_iff, quadratic_sign_eval, quadratic_bound_eval]
    constructor
    · intro i
      by_cases hi : i ∈ d.adjointSet
      · simp only [hi, ite_true]
        exact add_pos_of_nonneg_of_pos (bounds.sizeNum_nonneg i hi) hε
      · simpa only [hi, ite_false, zero_add] using hε
    · intro i
      by_cases hi : i ∈ d.adjointSet
      · simp only [hi, ite_true]
        exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (bounds.coeff_le i hi)) hε
      · simpa only [hi, ite_false, zero_add] using hε
  · rintro ⟨checks, size⟩
    refine ⟨?_, size, ?_⟩
    · intro i hi
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa only [quadratic_sign_eval, hi, ite_true] using
        ((quadraticPositive_iff _).1 (checks ε hε)).1 i
    · intro i hi
      apply sub_nonneg.mp
      apply (nonnegative_iff_positive_slack _).2
      intro ε hε
      simpa only [quadratic_bound_eval, hi, ite_true] using
        ((quadraticPositive_iff _).1 (checks ε hε)).2 i

end
end AlpogeBuckmaster.Translation.Adjoint
