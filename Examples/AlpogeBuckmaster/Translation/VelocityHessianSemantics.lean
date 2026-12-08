import PaperDefinitions

namespace AlpogeBuckmaster.Translation.VelocityHessian

open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape

noncomputable section

/-- Summing complex key Hessians and taking the real component gives the
paper's physical Hessian without imposing any differentiability at knots. -/
theorem shapeHess_component (P : ShapeParams) (D : TimeFieldData) (σ : ℝ)
    (y v w : Space) (i : Fin 3) :
    shapeHess P D σ y v w i =
      (∑ k ∈ D.keys, keyHess P k (D.amp k) σ y v w i).re := by
  simp only [shapeHess, sum_apply, Complex.re_sum]
  change (EuclideanSpace.proj i) (∑ k ∈ D.keys, _) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rfl

end
end AlpogeBuckmaster.Translation.VelocityHessian
