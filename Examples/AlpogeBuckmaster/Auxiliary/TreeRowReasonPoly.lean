import Certificate.TreeRowReasonPoly
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode
noncomputable section

private def gate (a b : Fin n) : ℝ := ((if (a.val : ℤ) - b.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (a b : Fin n) : gate a b = if a = b then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

private def total (scale : Tensor (Vec terms)) (rows : Tensor (Mat terms width))
    (o : Coord [width]) : ℝ :=
  ∑ x : Coord [terms], ∑ y : Coord [terms,width], scale x * rows y * gate (x 0) (y 0) * gate (o 0) (y 1)

private theorem total_at (scale : Tensor (Vec terms)) (rows : Tensor (Mat terms width)) (k : Fin width) :
    total scale rows (vecCoord k) = ∑ i : Fin terms, scale (vecCoord i) * rows (pairCoord i k) := by
  unfold total
  simp_rw [sumVector, sumMatrix]
  change (∑ i : Fin terms, ∑ j : Fin terms, ∑ e : Fin width,
      scale (vecCoord i) * rows (pairCoord j e) * gate i j * gate k e) = _
  simp [gate_eq, mul_ite]

theorem combinationResiduals_eval (scale : Tensor (Vec terms)) (rows : Tensor (Mat terms width))
    (target : Tensor (Vec width)) (ε : ℝ) (k : Fin width) :
    ((combinationResiduals terms width).eval
      (.cons scale (.cons rows (.cons target (.cons (fun _ => ε) .nil))))).get .here (vecCoord k) =
      ε - |(∑ i : Fin terms, scale (vecCoord i) * rows (pairCoord i k)) - target (vecCoord k)| := by
  change (∑ a : Coord [width], ∑ b : Coord [width], ∑ _ : Coord [],
    (ε - Real.sqrt ((total scale rows a - target b)^2)) * gate k (a 0) * gate k (b 0)) = _
  have scalar_sum (z : ℝ) : (∑ _ : Coord [], z) = z := by simp [Coord]
  simp only [scalar_sum]
  simp_rw [sumVector]
  change (∑ a : Fin width, ∑ b : Fin width,
    (ε - Real.sqrt ((total scale rows (vecCoord a) - target (vecCoord b))^2)) * gate k a * gate k b) = _
  simp [gate_eq, mul_ite, Real.sqrt_sq_eq_abs, total_at]

def CombinationChecks (scale : Tensor (Vec terms)) (rows : Tensor (Mat terms width))
    (target : Tensor (Vec width)) : Prop :=
  ∀ ε > 0, ∀ k : Fin width, 0 < ((combinationResiduals terms width).eval
    (.cons scale (.cons rows (.cons target (.cons (fun _ => ε) .nil))))).get .here (vecCoord k)

theorem CombinationChecks.coeff_eq {scale : Tensor (Vec terms)} {rows : Tensor (Mat terms width)}
    {target : Tensor (Vec width)} (checks : CombinationChecks scale rows target) (k : Fin width) :
    target (vecCoord k) = ∑ i : Fin terms, scale (vecCoord i) * rows (pairCoord i k) := by
  by_contra different
  let err := (∑ i : Fin terms, scale (vecCoord i) * rows (pairCoord i k)) - target (vecCoord k)
  have pass := checks |err| (abs_pos.mpr (sub_ne_zero.mpr fun h => different h.symm)) k
  rw [combinationResiduals_eval] at pass
  simp [err] at pass

end
end AlpogeBuckmaster.Translation.TreeRowReason
