import Certificate.CreditPatchGeometry
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.CreditPatch
open NumericalCertificates RealNode
noncomputable section

def GeometryChecks (knots : Tensor (Vec (n+1))) (height chargeFloor : ℝ) : Prop :=
  allPositive [[], [], [], [], [n]]
    ((geometryResiduals n).eval (.cons knots (.cons (fun _ => height) (.cons (fun _ => chargeFloor) .nil))))

private def gate (a b : ℤ) : ℝ := ((if a-b = 0 then 1 else 0 : ℤ) : ℝ)

private theorem pick (knots : Tensor (Vec n)) (i : Fin n) :
    (∑ u : Coord [n], gate (u 0).val i.val * knots u) = knots (vecCoord i) :=
  sum_delta_vector_fin knots i

theorem geometryChecks_values (knots : Tensor (Vec (n+1))) {height floor : ℝ}
    (h : GeometryChecks knots height floor) :
    0 < knots (vecCoord 0) ∧ knots (vecCoord 0) < knots (vecCoord (Fin.last n)) ∧
      0 < height ∧ 0 < floor ∧ StrictMono (knots ∘ vecCoord) := by
  let o : Coord [] := fun i => Fin.elim0 i
  have inner := h.1 o
  change 0 < ∑ u : Coord [n+1], gate (u 0).val 0 * knots u at inner
  rw [show (0 : ℤ) = ((0 : Fin (n+1)).val : ℤ) from by simp, pick] at inner
  have width := h.2.1 o
  change 0 < ∑ u : Coord [n+1], (gate (u 0).val n - gate (u 0).val 0) * knots u at width
  simp only [sub_mul, Finset.sum_sub_distrib] at width
  change 0 < (∑ u : Coord [n+1], gate (u 0).val (Fin.last n).val * knots u) -
    ∑ u : Coord [n+1], gate (u 0).val (0 : Fin (n+1)).val * knots u at width
  rw [pick, pick] at width
  refine ⟨inner, sub_pos.mp width, h.2.2.1 o, h.2.2.2.1 o, Fin.strictMono_iff_lt_succ.mpr ?_⟩
  intro i
  have gap := h.2.2.2.2.1 (vecCoord i)
  change 0 < ∑ u : Coord [n+1], (gate (u 0).val ((i.val : ℤ)+1) - gate (u 0).val i.val) * knots u at gap
  simp only [sub_mul, Finset.sum_sub_distrib, ← Nat.cast_succ] at gap
  change 0 < (∑ u : Coord [n+1], gate (u 0).val i.succ.val * knots u) -
    ∑ u : Coord [n+1], gate (u 0).val i.castSucc.val * knots u at gap
  rw [pick, pick] at gap
  exact sub_pos.mp gap

end
end AlpogeBuckmaster.Translation.CreditPatch
