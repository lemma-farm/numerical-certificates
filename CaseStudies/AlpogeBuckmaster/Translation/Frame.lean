import Translation.ParameterDomain
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace AlpogeBuckmaster.Translation.Parameters
open NumericalCertificates RealNode
noncomputable section

/-- Decode the same entries and orientation used by the DSL contraction. -/
def frameMatrix (a : Tensor (Mat k k)) : Matrix (Fin k) (Fin k) ℝ :=
  fun i j => a (pairCoord i j)

/-- A single inverse works at every positive slack. This converts the residual
used by the indexed certificate into the raw frame invertibility condition. -/
theorem frame_unit_of_inverse_residual (a b : Tensor (Mat k k))
    (h : ∀ ε : ℝ, 0 < ε → ∀ i j : Fin k,
      0 < ε - |((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        - (if i = j then 1 else 0)|) :
    IsUnit (frameMatrix a) := by
  have hab : frameMatrix a * frameMatrix b = 1 := by
    ext i j
    have he := h (|((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        - (if i = j then 1 else 0)|)
    by_contra hne
    have ne : ((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        ≠ (if i = j then 1 else 0) := by
      simpa [matmul_apply, Matrix.mul_apply, Matrix.one_apply, frameMatrix] using hne
    simpa using he (abs_pos.mpr (sub_ne_zero.mpr ne)) i j
  exact .of_mul_eq_one _ hab

/-- The inverse tensor adds no mathematical strength to the paper's condition. -/
theorem frame_unit_iff (a : Tensor (Mat k k)) :
    IsUnit (frameMatrix a) ↔ ∃ b : Tensor (Mat k k), ∀ ε : ℝ, 0 < ε → ∀ i j : Fin k,
      0 < ε - |((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        - (if i = j then 1 else 0)| := by
  constructor
  · intro hu
    obtain ⟨B,hB⟩ := hu.exists_right_inv
    let b : Tensor (Mat k k) := fun x => B (x 0) (x 1)
    have hb (i j : Fin k) : b (pairCoord i j) = B i j := rfl
    refine ⟨b, fun ε hε i j => ?_⟩
    have he := congrArg (fun C : Matrix (Fin k) (Fin k) ℝ => C i j) hB
    have hv : ((matmul k k k).eval (.cons a (.cons b .nil))).get .here (pairCoord i j)
        = (if i = j then 1 else 0) := by
      simpa [matmul_apply, Matrix.mul_apply, Matrix.one_apply, frameMatrix, hb] using he
    simpa [hv] using hε
  · rintro ⟨b,hb⟩
    exact frame_unit_of_inverse_residual a b hb

end
end AlpogeBuckmaster.Translation.Parameters
