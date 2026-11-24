import Translation.CellReductionPivotPolynomial

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates Polynomial
open CellReductionCredit (ScalarMap scalarAt constant)
open CellReductionPivot
noncomputable section

/-- A reference-coordinate power has one compiled scalar coefficient per monomial. -/
def referencePowerView (lo hi : ScalarMap P) (n : ℕ) : Poly P :=
  let width := binary .sub hi lo
  let slope := binary .div (constant 2) width
  let shift := binary .div (binary .sub (binary .sub (constant 0) lo) hi) width
  List.ofFn fun i : Fin (n + 1) =>
    (i.val, binary .mul (binary .mul (power slope i.val) (power shift (n - i.val)))
      (constant (n.choose i.val)))

theorem referencePowerView_eq (lo hi : ScalarMap P) (n : ℕ) (w : Tensor P) :
    (referencePowerView lo hi n).decode w =
      ((C 2 * X - C (scalarAt lo w) - C (scalarAt hi w)) *
        C (scalarAt hi w - scalarAt lo w)⁻¹) ^ n := by
  let a := scalarAt lo w
  let b := scalarAt hi w
  have affine :
      (C 2 * X - C a - C b) * C (b - a)⁻¹ =
        C (2 / (b - a)) * X + C ((0 - a - b) / (b - a)) := by
    simp only [div_eq_mul_inv, map_mul, map_sub, map_zero]
    ring
  change (referencePowerView lo hi n).decode w = ((C 2 * X - C a - C b) * C (b - a)⁻¹) ^ n
  rw [affine, add_pow]
  simp only [referencePowerView, Poly.decode, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, binary_eval, Arithmetic.scalar, CellReductionCredit.constant_eval,
    power_eval, Int.cast_ofNat, Int.cast_natCast, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  change monomial i.val ((2 / (b - a)) ^ i.val * ((0 - a - b) / (b - a)) ^ (n - i.val) *
    (n.choose i.val : ℝ)) =
    (C (2 / (b - a)) * X) ^ i.val * C ((0 - a - b) / (b - a)) ^ (n - i.val) * (n.choose i.val : Polynomial ℝ)
  rw [← C_mul_X_pow_eq_monomial]
  simp only [map_mul, map_pow, map_natCast, mul_pow]
  ring

end
end AlpogeBuckmaster.Translation.AssemblyRows
