import Auxiliary.ComplexCoordinates
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode ComplexNode.CoordinateEvaluation
open private lookup from NumericalCertificates.Real
noncomputable section

private def signAt (sign : Fin p → ℤ) (i : Expr V .int) : Expr V .real :=
  Expr.sumRange p fun j => δ[i, .integer j] * Expr.toReal (.integer (if h : j < p then sign ⟨j,h⟩ else 0))

/-- Apply the integer sign of each flattened derivative component. -/
def diagonalReflector (sign : Fin p → ℤ) : TensorMap [CVec p] [CVec p] :=
  tensorMap [a] =>
    letTensor out : CVec p := ∑ᵀ (i) over [a[i] as z] => Expr.toComplex (signAt sign i) * z;
    yieldTensors [out]

private theorem signAt_eval (sign : Fin p → ℤ) (i : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (a : Fin p) (ha : i.eval env = a.val) :
    (signAt sign i).eval env = (sign a : ℝ) := by
  rw [signAt, Expr.eval_sumRange, Finset.sum_eq_single_of_mem a.val (Finset.mem_range.mpr a.isLt)]
  · change ((if i.eval env - (a.val : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
      ((if h : a.val < p then sign ⟨a.val,h⟩ else 0 : ℤ) : ℝ) = _
    simp [ha, a.isLt]
  · intro j _ hj
    change ((if i.eval env - (j : ℤ) = 0 then 1 else 0 : ℤ) : ℝ) *
      ((if h : j < p then sign ⟨j,h⟩ else 0 : ℤ) : ℝ) = 0
    simp [ha, sub_eq_zero, Ne.symm hj]

theorem diagonalReflector_eval (sign : Fin p → ℤ) (x : Tuple Tensor [CVec p]) (i : Fin p) :
    ((diagonalReflector sign).eval x).get .here (vecCoord i) = (sign i : ℂ) * x.get .here (vecCoord i) := by
  cases x with
  | cons z tail =>
    cases tail
    let vars (u : Coord [p]) {k : Kind} (v : Variable [p] [CVec p] k) : Scalar k :=
      lookup (vecCoord i) (.cons u .nil) (.cons z .nil) v
    have weight (u : Coord [p]) : (signAt sign (.var (.outputAxis 0))).eval (@vars u) = (sign i : ℝ) :=
      signAt_eval sign _ _ i rfl
    change (∑ u : Coord [p], ((signAt sign (.var (.outputAxis 0))).eval (@vars u) : ℂ) * z u *
      ((gate i (axis u) : ℤ) : ℂ)) = _
    simp only [weight, Complex.ofReal_intCast, sum_gate_vec]
    rfl

end
end AlpogeBuckmaster.Translation.FourierReference
