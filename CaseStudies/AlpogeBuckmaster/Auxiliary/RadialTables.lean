import Auxiliary.RadialBudget
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates RealNode
noncomputable section

private def gate (i j : ℤ) : ℝ := ((if i - j = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  by_cases h : i = j <;> simp [gate, sub_eq_zero, h, show i.val = j.val ↔ i = j from Fin.ext_iff.symm]

/-- A slice entry is the corresponding entry of the shared witness, including
the first and last entries of a block ending exactly at the witness boundary. -/
theorem slice_eval (w : Slot Γ (Vec m)) (env : Tuple Tensor Γ) (offset : ℕ) (h : offset+l ≤ m)
    (i : Fin l) : (slice w offset).eval env (vecCoord i) =
      env.get w (vecCoord ⟨offset+i.val, by omega⟩) := by
  let atIndex : Fin m := ⟨offset+i.val, by omega⟩
  change (∑ u : Coord [m], gate (u 0).val ((offset : ℤ)+i.val) * env.get w u) = _
  rw [sumVector]
  have pos : ((offset : ℤ)+i.val) = (atIndex.val : ℤ) := by simp [atIndex]
  simp_rw [pos]
  change (∑ j : Fin m, gate j.val atIndex.val * env.get w (vecCoord j)) = _
  simp_rw [gate_fin]
  simp [ite_mul]
  rfl

private def mx (a c : ℝ) := (a+c+Real.sqrt ((a-c)^2))/2

private theorem mx_eq (a c : ℝ) : mx a c = max a c := by
  unfold mx
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a c with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

set_option maxHeartbeats 1500000 in
/-- The DSL mass is exactly the shell and exterior cost used by the radial
integral bound. Only the first m+2 entries of either sequence are read. -/
theorem mass_eval (m p : ℕ) (hp : 2 ≤ p) (knots heights : Slot Γ (Vec (m+2))) (env : Tuple Tensor Γ)
    (r b : ℕ → ℝ)
    (hr : ∀ i : Fin (m+2), env.get knots (vecCoord i) = r i)
    (hb : ∀ i : Fin (m+2), env.get heights (vecCoord i) = b i) (o : Coord []) :
    (mass m p knots heights).eval env o =
      (∑ i ∈ Finset.range (m+1), 4 * Real.pi * (r (i+1)^3-r i^3) *
        (max (b i) (b (i+1)))^p / 3) +
      4 * Real.pi * (b (m+1)^p * r (m+1)^3 / (2*p-3 : ℕ)) := by
  let cost (i j : ℤ) (ri rj bi bj : ℝ) :=
    4*Real.pi*(gate j (i+1) * (rj^3-ri^3) * (mx bi bj)^p / 3 +
      gate i ((m : ℤ)+1) * gate j i * ri^3 * bi^p / ((2*(p : ℤ)-3 : ℤ) : ℝ))
  change (∑ i : Coord [m+2], ∑ j : Coord [m+2], ∑ u : Coord [m+2], ∑ v : Coord [m+2],
    cost (i 0).val (j 0).val (env.get knots i) (env.get knots j) (env.get heights u) (env.get heights v) *
      gate (i 0).val (u 0).val * gate (j 0).val (v 0).val) = _
  simp_rw [sumVector]
  change (∑ i : Fin (m+2), ∑ j : Fin (m+2), ∑ u : Fin (m+2), ∑ v : Fin (m+2),
    cost i.val j.val (env.get knots (vecCoord i)) (env.get knots (vecCoord j))
      (env.get heights (vecCoord u)) (env.get heights (vecCoord v)) *
      gate i.val u.val * gate j.val v.val) = _
  simp only [gate_fin]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  trans ∑ i : Fin (m+2), ∑ j : Fin (m+2), cost i.val j.val (r i) (r j) (b i) (b j)
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hr i, hr j, hb i, hb j]
  let shell (i : ℕ) := 4 * Real.pi * (r (i+1)^3-r i^3) * (max (b i) (b (i+1)))^p / 3
  rw [Fin.sum_univ_castSucc]
  have interior (i : Fin (m+1)) :
      (∑ j : Fin (m+2), cost i.castSucc.val j.val (r i.castSucc) (r j) (b i.castSucc) (b j)) =
      shell i := by
    have notLast : gate (i.castSucc.val : ℤ) ((m : ℤ)+1) = 0 := by
      simp [gate, sub_eq_zero, show (i.val : ℤ) ≠ (m : ℤ)+1 by omega]
    have nextIndex (j : Fin (m+2)) : gate j.val ((i.castSucc.val : ℤ)+1) = if j = i.succ then 1 else 0 := by
      convert gate_fin j i.succ using 2; simp
    simp only [cost, notLast, nextIndex, zero_mul, zero_div, add_zero, ite_mul, ite_div, mul_ite,
      one_mul, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [shell, mx_eq]
    ring
  simp_rw [interior]
  rw [Fin.sum_univ_eq_sum_range shell]
  apply congrArg (_ + ·)
  let last := Fin.last (m+1)
  have past (j : Fin (m+2)) : gate (j.val : ℤ) ((last.val : ℤ)+1) = 0 := by
    have h : (j.val : ℤ) ≠ (last.val : ℤ)+1 := by dsimp [last]; omega
    simp [gate, sub_eq_zero, h]
  have atLast : gate (last.val : ℤ) ((m : ℤ)+1) = 1 := by simp [gate, last]
  change (∑ j : Fin (m+2), cost last.val j.val (r last) (r j) (b last) (b j)) = _
  have denom : ((2*(p : ℤ)-3 : ℤ) : ℝ) = ((2*p-3 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 3 ≤ 2*p)]
    push_cast
    ring
  simp only [cost, past, atLast, gate_fin, ite_mul, ite_div, mul_ite, one_mul, zero_mul,
    zero_div, mul_zero, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true, denom]
  dsimp [last]
  ring

/-- Read a packed block as a sequence for the radial integration theorem. -/
def packedEntry (w : Tensor (Vec width)) (offset i : ℕ) : ℝ :=
  if h : offset+i < width then w (vecCoord ⟨offset+i,h⟩) else 0

theorem slice_packedEntry (w : Slot Γ (Vec width)) (env : Tuple Tensor Γ)
    (offset : ℕ) (h : offset+l ≤ width) (i : Fin l) :
    (slice w offset).eval env (vecCoord i) = packedEntry (env.get w) offset i := by
  rw [slice_eval w env offset h i]
  simp [packedEntry, show offset+i.val < width by omega]

/-- Both tables used in this mass calculation are slices of one finite tensor. -/
theorem mass_after_slices (m p : ℕ) (hp : 2 ≤ p) (w : Slot Γ (Vec width))
    (env : Tuple Tensor Γ) (knots heights : ℕ) (hk : knots+(m+2) ≤ width)
    (hb : heights+(m+2) ≤ width) (o : Coord []) :
    let r := packedEntry (env.get w) knots
    let b := packedEntry (env.get w) heights
    let rs := (slice (l := m+2) w knots).eval env
    let bs := (slice (l := m+2) w heights).eval env
    (mass m p (.next .here) .here).eval (.cons bs (.cons rs env)) o =
      (∑ i ∈ Finset.range (m+1), 4 * Real.pi * (r (i+1)^3-r i^3) *
        (max (b i) (b (i+1)))^p / 3) +
      4 * Real.pi * (b (m+1)^p * r (m+1)^3 / (2*p-3 : ℕ)) := by
  apply mass_eval m p hp
  · exact slice_packedEntry w env knots hk
  · exact slice_packedEntry w env heights hb

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
