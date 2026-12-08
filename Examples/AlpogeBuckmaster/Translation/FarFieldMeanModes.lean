import Auxiliary.FarFieldMeanFromHessian
import Auxiliary.FarFieldValues
import Translation.FarFieldVortModes
import Translation.FourierReference

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates ComplexNode Breakdown Breakdown.CertCell CellCalculus GivenShape Classical
open FarFieldVort (HessianMode modeTensor curlMode curlMode_eval labelGrad_zero_vorticityGrad)
noncomputable section

/-- A map for the zero Fourier Hessian mode supplies the exact mean matrix
used by both exterior vorticity-gradient checks. -/
theorem meanCoefficient_eval_of_hessian_mode (w : Tensor W) (p : ℝ × ℝ) (m : ℕ)
    (H : ℝ → Space → (Space →L[ℝ] Space →L[ℝ] Space))
    (coeff : TensorMap [W, R0, R0] [HessianMode])
    (mode_eq : coeff.eval (planeInput w p) =
      .cons (modeTensor (modeSecondDeriv (0, 0) H 0 (planePoint p))) .nil)
    (continuousHess : ∀ ijl : Fin 3 × Fin 3 × Fin 3,
      Continuous (fun z : ℝ × ℝ => axialRot (-z.2) (H z.1 (axialRot z.2 (planePoint p))
        (axialRot z.2 (unitVector ijl.2.1)) (axialRot z.2 (unitVector ijl.2.2))) ijl.1)) :
    (coeff.pipeMaps curlMode).eval (planeInput w p) =
      .cons (fun x => labelGrad m (0, 0) (vorticityGradOf H) p (x 0,x 1)) .nil := by
  rw [TensorMap.pipeMaps_eval, mode_eq, curlMode_eval]
  apply congrArg (fun t : Tensor (CMat 3 3) => (.cons t .nil : Tuple Tensor [CMat 3 3]))
  funext x
  exact (labelGrad_zero_vorticityGrad m H p continuousHess (x 0) (x 1)).symm

/-- For the packed reference it suffices to evaluate the grouped key
Hessians with the same mirror-knot convention as the paper. -/
theorem meanCoefficient_eval_of_reference_mode (w : Tensor W) (p : ℝ × ℝ) (m : ℕ)
    (P : ShapeParams) (F : TimeFieldData)
    (waves : FourierReference.HessianWaves P F) (modes : FourierReference.ExactModes P F)
    (coeff : TensorMap [W, R0, R0] [HessianMode])
    (mode_eq : coeff.eval (planeInput w p) = .cons (modeTensor (fun ijl =>
      if KnotZero.planeOf (planePoint p) ∈ mirrorKnots P F then 0 else
        ∑ κ ∈ FourierReference.matchingKeys P.azimuthOrder F (0, 0),
          keyHess P κ (F.amp κ) 0 (planePoint p) (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1)) .nil) :
    (coeff.pipeMaps curlMode).eval (planeInput w p) =
      .cons (fun x => labelGrad m (0, 0) (vorticityGradOf (knotZeroHess P F)) p (x 0,x 1)) .nil := by
  apply meanCoefficient_eval_of_hessian_mode w p m (knotZeroHess P F) coeff
  · rw [mode_eq]
    apply congrArg (fun h => (Tuple.cons (modeTensor h) .nil : Tuple Tensor [HessianMode]))
    funext ijl
    exact (modes.hessian (0, 0) 0 (planePoint p) ijl).symm
  · intro ijl
    simpa only [zero_add] using FourierReference.continuous_rotatedHess P F waves 0 (planePoint p) ijl

end
end AlpogeBuckmaster.Translation.FarField
