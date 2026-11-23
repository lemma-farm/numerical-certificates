import Certificate.AdjointEnclosurePack
import Translation.AppendBlock

namespace AlpogeBuckmaster.Translation.AdjointEnclosure
open NumericalCertificates RealNode ComplexNode
noncomputable section

def packData (v : Tensor (CVec a)) (h : Tensor (Vec b)) : Tensor (AppendBlock.Data a b) :=
  ((pack a b).eval (.cons v (.cons h .nil))).get .here

theorem pack_eval (v : Tensor (CVec a)) (h : Tensor (Vec b)) :
    (pack a b).eval (.cons v (.cons h .nil)) = .cons (packData v h) .nil := by
  unfold packData
  cases (pack a b).eval (.cons v (.cons h .nil)) with
  | cons w rest => cases rest; rfl

private def gate (i j : ℤ) : ℂ := (((if i-j=0 then 1 else 0 : ℤ) : ℝ) : ℂ)

private theorem gate_eq (i j : ℤ) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, apply_ite]

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  simp [gate_eq, Fin.ext_iff]

private theorem selected (v : Coord [n] → ℂ) (a : ℤ) (i : Fin n) :
    (∑ u : Coord [n], gate (a+(u 0).val) (a+i.val)*v u) = v (vecCoord i) := by
  rw [sumVector]
  change (∑ j : Fin n, gate (a+j.val) (a+i.val)*v (vecCoord j)) = _
  have same (j : Fin n) : gate (a+j.val) (a+i.val) = gate j.val i.val := by simp [gate_eq]
  simp [same, gate_fin, ite_mul]

private theorem absent (v : Coord [n] → ℂ) (a j : ℤ) (miss : ∀ i : Fin n, a+i.val ≠ j) :
    (∑ u : Coord [n], gate (a+(u 0).val) j*v u) = 0 := by
  apply Finset.sum_eq_zero
  intro u _
  simp [gate_eq, miss (u 0)]

private theorem pack_entry (v : Tensor (CVec a)) (h : Tensor (Vec b)) (i : Fin (a+b)) :
    packData v h (vecCoord i) =
      (∑ u : Coord [a], gate (u 0).val i.val * v u) +
      (∑ u : Coord [b], gate (a+(u 0).val) i.val * (h u : ℂ)) := by
  let front (o : Coord [a+b]) := ∑ u : Coord [a], gate (u 0).val (o 0).val * v u
  let tail (o : Coord [a+b]) := ∑ u : Coord [b], gate (a+(u 0).val) (o 0).val * (h u : ℂ)
  change (∑ u : Coord [a+b], ∑ w : Coord [a+b], (front u + tail w) * gate i.val (u 0).val *
    gate i.val (w 0).val) = front (vecCoord i) + tail (vecCoord i)
  simp_rw [sumVector]
  change (∑ j : Fin (a+b), ∑ k : Fin (a+b), (front (vecCoord j) + tail (vecCoord k)) * gate i.val j.val *
    gate i.val k.val) = front (vecCoord i) + tail (vecCoord i)
  simp [gate_fin, mul_ite]

theorem pack_prefix (v : Tensor (CVec a)) (h : Tensor (Vec b)) : AppendBlock.baseData b (packData v h) = v := by
  funext u
  let i : Fin a := u 0
  have hu : vecCoord i = u := by funext j; exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [← hu, AppendBlock.baseData_entry, pack_entry]
  change (∑ k : Coord [a], gate (k 0).val i.val * v k) +
    (∑ k : Coord [b], gate (a+(k 0).val) i.val * (h k : ℂ)) = v (vecCoord i)
  have first := selected v 0 i
  simp only [zero_add] at first
  have last := absent (fun k => (h k : ℂ)) a i.val (by intro j; have hi := i.isLt; omega)
  rw [first, last, add_zero]

theorem pack_suffix (v : Tensor (CVec a)) (h : Tensor (Vec b)) : AppendBlock.blockData a (packData v h) = h := by
  funext u
  let i : Fin b := u 0
  have hu : vecCoord i = u := by funext j; exact Fin.cases rfl (fun k => Fin.elim0 k) j
  rw [← hu, AppendBlock.blockData_entry, pack_entry]
  simp only [Nat.cast_add]
  have first := absent v 0 (a+i.val) (by intro j; have hj := j.isLt; omega)
  simp only [zero_add] at first
  rw [first, selected (fun k => (h k : ℂ)) a i, zero_add, Complex.ofReal_re]

end
end AlpogeBuckmaster.Translation.AdjointEnclosure
