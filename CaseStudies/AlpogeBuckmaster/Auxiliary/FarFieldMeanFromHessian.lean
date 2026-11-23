import Certificate.FarFieldMeanFromHessian
import Auxiliary.FarFieldVort
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.FarFieldVort

open NumericalCertificates ComplexNode Breakdown
open private curlModeStep from Certificate.FarFieldMeanFromHessian
open private gate gate_eq sumHessian from Auxiliary.DefectFields
open private tensorAlt from Auxiliary.FarFieldVort
open private withVars restrictIndex from NumericalCertificates.DSL
open private sumPositions from NumericalCertificates.Real
noncomputable section

private theorem sumComplexHessian (f : Coord [3,3,3] → ℂ) :
    ∑ u, f u = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, f (Fin.cases i (pairCoord j l)) := by
  apply Complex.ext <;> simp only [Complex.re_sum, Complex.im_sum, sumHessian]

def modeTensor (h : Fin 3 × Fin 3 × Fin 3 → ℂ) : Tensor HessianMode := fun u => h (u 0,u 1,u 2)

theorem curlMode_eval (h : Fin 3 × Fin 3 × Fin 3 → ℂ) :
    curlMode.eval (.cons (modeTensor h) .nil) =
      .cons (fun u => curlGradOfSecondDeriv h (u 0,u 1)) .nil := by
  apply congrArg (fun t : Tensor (CMat 3 3) => (Tuple.cons t .nil : Tuple Tensor [CMat 3 3]))
  funext u
  change (curlModeStep .here).eval (.cons (modeTensor h) .nil) u = _
  let i := u 0
  let j := u 1
  trans ∑ v : Coord [3,3,3], (tensorAlt i (v 2) (v 0) : ℂ) * modeTensor h v * (gate j (v 1) : ℂ)
  · simp only [curlModeStep, withVars, restrictIndex, indexEq, Expr.fromInteger,
      Step.eval, selectTensors, sumPositions]
    refine Finset.sum_congr rfl fun v _ => ?_
    change (((((i.val : ℤ) : ℝ) - ((v 2).val : ℤ)) *
      ((((v 2).val : ℤ) : ℝ) - ((v 0).val : ℤ)) *
      ((((v 0).val : ℤ) : ℝ) - (i.val : ℤ)) / 2 : ℝ) : ℂ) *
      modeTensor h v * (gate j (v 1) : ℂ) = _
    simp [tensorAlt]
  · rw [sumComplexHessian, Finset.sum_comm]
    change (∑ b : Fin 3, ∑ m : Fin 3, ∑ a : Fin 3,
      (tensorAlt i a m : ℂ) * h (m,b,a) * (gate j b : ℂ)) = _
    simp only [← Finset.sum_mul]
    rw [show (∑ b : Fin 3, (∑ m : Fin 3, ∑ a : Fin 3,
        (tensorAlt i a m : ℂ) * h (m,b,a)) * (gate j b : ℂ)) =
        ∑ m : Fin 3, ∑ a : Fin 3, (tensorAlt i a m : ℂ) * h (m,j,a) from by
          simp [gate_eq, apply_ite]]
    rw [Finset.sum_comm]
    rfl

end
end AlpogeBuckmaster.Translation.FarFieldVort
