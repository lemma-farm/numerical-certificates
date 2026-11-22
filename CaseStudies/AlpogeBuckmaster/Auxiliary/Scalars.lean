import Certificate.Scalars

namespace AlpogeBuckmaster.Translation
open NumericalCertificates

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
