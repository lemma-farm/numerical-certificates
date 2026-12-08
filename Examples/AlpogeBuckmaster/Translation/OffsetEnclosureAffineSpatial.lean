import Translation.DefectFields

namespace AlpogeBuckmaster.Translation.OffsetEnclosure
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellReduction.Instantiation
open private sum_coord from Translation.DefectFieldsCoordinates
noncomputable section

/-- Spatial differentiation of an affine profile leaves the parameter
weights fixed. Every term uses the shape passed to the affine profile. -/
theorem affineJacobian (P : ShapeParams) (g : OriginProfile) (centre : TimeFieldData)
    (gt : Fin k → OriginProfile) (tangent : Fin k → TimeFieldData) (q : Fin k → ℝ)
    (t : ℝ) (y : Space) (i j : Fin 3)
    (dc : DifferentiableAt ℝ (shapeInfoField (withOrigin P g) centre t) y)
    (dt : ∀ l, DifferentiableAt ℝ (shapeInfoField (withOrigin P (gt l)) (tangent l) t) y) :
    DefectFields.jacobian (affineField P g centre gt tangent q) t y i j =
      DefectFields.jacobian (shapeInfoField (withOrigin P g) centre) t y i j +
      ∑ l, q l * DefectFields.jacobian (shapeInfoField (withOrigin P (gt l)) (tangent l)) t y i j := by
  have deriv (l : Fin k) (_ : l ∈ Finset.univ) : DifferentiableAt ℝ
      (fun z => q l • shapeInfoField (withOrigin P (gt l)) (tangent l) t z) y := (dt l).const_smul (q l)
  unfold DefectFields.jacobian affineField
  rw [fderiv_fun_add dc (DifferentiableAt.fun_sum deriv), fderiv_fun_sum deriv]
  simp only [fderiv_fun_const_smul (dt _), add_apply, sum_apply, smul_apply,
    PiLp.add_apply, sum_coord, PiLp.smul_apply, smul_eq_mul]

/-- The paper's affine Hessian is the sum of the same moved, weighted
centre and tangent Hessians, in Cartesian component order. -/
theorem affineHessian (P : ShapeParams) (g : OriginProfile) (centre : TimeFieldData)
    (gt : Fin k → OriginProfile) (tangent : Fin k → TimeFieldData) (q : Fin k → ℝ)
    (t : ℝ) (y : Space) (i j l : Fin 3) :
    DefectFields.hessian (affineSecondDeriv P g centre gt tangent q t y) i j l =
      DefectFields.hessian (shapeHess (withOrigin P g) centre t y) i j l +
      ∑ a, q a * DefectFields.hessian (shapeHess (withOrigin P (gt a)) (tangent a) t y) i j l := by
  simp only [DefectFields.hessian, affineSecondDeriv, add_apply, sum_apply, smul_apply,
    PiLp.add_apply, sum_coord, PiLp.smul_apply, smul_eq_mul]

end
end AlpogeBuckmaster.Translation.OffsetEnclosure
