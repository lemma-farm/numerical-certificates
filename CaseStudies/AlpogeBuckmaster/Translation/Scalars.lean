import NumericalCertificates.DSL
import NumericalCertificates.Real

namespace AlpogeBuckmaster.Translation
open NumericalCertificates

abbrev R0 : TensorTy := ⟨.real, []⟩

/-- The two strict upper bounds in the transfer and first smallness clauses.
Input order is transfer loss, total coercivity constant, weight, sup bound. -/
def strictBounds : TensorMap [R0, R0, R0, R0] [R0, R0] :=
  tensorMap [loss, total, weight, sup] =>
    letTensor transfer : R0 := ∑ᵀ () over [loss[] as t] => 1 - t;
    letTensor small : R0 := ∑ᵀ () over [total[] as c, weight[] as w, sup[] as m] =>
      1 - 2 * c * (1 / Expr.sqrt (2 * Expr.pi * (2 * Expr.sqrt w))) * m;
    yieldTensors [transfer, small]

def inputs (loss total weight sup : ℝ) : Tuple Tensor [R0, R0, R0, R0] :=
  .cons (fun _ => loss) (.cons (fun _ => total) (.cons (fun _ => weight) (.cons (fun _ => sup) .nil)))

theorem strictBounds_iff (loss total weight sup : ℝ) :
    allPositive [[], []] (strictBounds.eval (inputs loss total weight sup)) ↔
    loss < 1 ∧ 2 * total * (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt weight))) * sup < 1 := by
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], (((1 : ℤ) : ℝ) - loss)) ∧
    (∀ _ : Coord [], 0 < ∑ _ : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (((1 : ℤ) : ℝ) - ((2 : ℤ) : ℝ) * total * (((1 : ℤ) : ℝ) / Real.sqrt (((2 : ℤ) : ℝ) * Real.pi * (((2 : ℤ) : ℝ) * Real.sqrt weight))) * sup)) ∧ True) ↔ _
  simp [Coord, sub_pos]

end AlpogeBuckmaster.Translation
