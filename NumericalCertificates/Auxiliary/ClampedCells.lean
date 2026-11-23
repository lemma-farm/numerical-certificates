import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.MinMax

namespace NumericalCertificates

/-- Summing each cell's increment up to a clamped query recovers the selected
piece. The first cell includes its left endpoint value. The pieces may take
values in any additive commutative group and only have to agree at knots. -/
theorem sum_clamped_cell_increments {α E : Type*} [LinearOrder α] [AddCommGroup E]
    {n : ℕ} (x : Fin (n+1) → α) (mono : Monotone x) (f : Fin n → α → E)
    (node : Fin (n+1) → E)
    (left : ∀ i, f i (x i.castSucc) = node i.castSucc)
    (right : ∀ i, f i (x i.succ) = node i.succ)
    (j : Fin n) (z : α) (lo : x j.castSucc ≤ z) (hi : z ≤ x j.succ) :
    (∑ i : Fin n, (f i (min (x i.succ) (max (x i.castSucc) z)) -
      (if i.val = 0 then 0 else f i (x i.castSucc)))) = f j z := by
  let g (b : Fin (n+1)) : E :=
    if b.val = 0 then 0 else if b.val ≤ j.val then node b else f j z
  have step (i : Fin n) :
      f i (min (x i.succ) (max (x i.castSucc) z)) -
        (if i.val = 0 then 0 else f i (x i.castSucc)) = g i.succ - g i.castSucc := by
    have ordered := mono (Fin.castSucc_le_succ i)
    rcases lt_trichotomy i j with h | h | h
    · have before : i.succ ≤ j.castSucc := h
      have u := (mono before).trans lo
      have le : i.val ≤ j.val := Nat.le_of_lt h
      simp [min_eq_left u, max_eq_right (ordered.trans u), right, left, g,
        show i.val+1 ≤ j.val from h, le, -Fin.val_eq_zero_iff]
    · subst i
      simp [min_eq_right hi, max_eq_right lo, left, g, -Fin.val_eq_zero_iff, Nat.not_succ_le_self]
    · have after : j.succ ≤ i.castSucc := h
      have l := hi.trans (mono after)
      have pos : i.val ≠ 0 := by change j.val < i.val at h; omega
      have gt : ¬ i.val ≤ j.val := Nat.not_le_of_gt h
      have gt' : ¬ i.val+1 ≤ j.val := by omega
      simp [min_eq_right ordered, max_eq_left l, g, pos, gt, gt', -Fin.val_eq_zero_iff]
  simp_rw [step]
  have tel : (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using (Fin.sum_univ_succ g).symm.trans (Fin.sum_univ_castSucc g)
  rw [tel]
  have pos : n ≠ 0 := by have := j.isLt; omega
  simp [g, pos, Nat.not_le_of_gt j.isLt]

end NumericalCertificates
