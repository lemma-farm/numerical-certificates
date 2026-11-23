import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Order.OrderClosed

namespace NumericalCertificates
open Filter Set
open scoped Topology

private theorem hasDerivAt_join {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {d : E} {b : ℝ}
    (v : f b = g b) (L : HasDerivAt f d b) (R : HasDerivAt g d b) :
    HasDerivAt (fun u => if u < b then f u else g u) d b := by
  have l : HasDerivWithinAt (fun u => if u < b then f u else g u) d (Iic b) b := by
    apply L.hasDerivWithinAt.congr
    · intro u hu
      rcases (show u ≤ b from hu).lt_or_eq with h | rfl <;> simp_all
    · simp [v]
  have r : HasDerivWithinAt (fun u => if u < b then f u else g u) d (Ici b) b := by
    apply R.hasDerivWithinAt.congr
    · intro u hu
      simp [not_lt.mpr (show b ≤ u from hu)]
    · simp
  simpa using l.union r

/-- Differentiation of pieces indexed by the number of interior knots at or
below the query. The two end pieces extend beyond the first and last knots. -/
theorem hasDerivAt_counted_piece {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (bs : List ℝ) (sorted : bs.Pairwise (· < ·)) (f df : ℕ → ℝ → E)
    (der : ∀ i ≤ bs.length, ∀ z, HasDerivAt (f i) (df i z) z)
    (joins : ∀ (i : ℕ) (h : i < bs.length),
      f i bs[i] = f (i+1) bs[i] ∧ df i bs[i] = df (i+1) bs[i]) (z : ℝ) :
    let count (y : ℝ) := (bs.filter (fun b => decide (b ≤ y))).length
    HasDerivAt (fun y => f (count y) y) (df (count z) z) z := by
  induction bs generalizing f df z with
  | nil => exact der 0 (by simp) z
  | cons b bs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
    let count (y : ℝ) := (bs.filter (fun c => decide (c ≤ y))).length
    have zero (u : ℝ) (hu : u ≤ b) : count u = 0 := by
      simp only [count, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro c hc
      simp [(hu.trans_lt (first c hc)).not_ge]
    have fzero := der 0 (by simp) z
    have rest (y : ℝ) : HasDerivAt (fun u => f (count u+1) u) (df (count y+1) y) y :=
      ih tail (fun i => f (i+1)) (fun i => df (i+1))
        (fun i hi u => der (i+1) (by simp; omega) u)
        (fun i hi => joins (i+1) (by simpa using hi)) y
    have select (u : ℝ) :
        ((b::bs).filter (fun c => decide (c ≤ u))).length =
          if u < b then 0 else count u+1 := by
      by_cases h : u < b
      · simpa only [List.filter_cons, decide_eq_false (not_le.mpr h), Bool.false_eq_true,
          ite_false, ite_true, h] using zero u h.le
      · simp [h, le_of_not_gt h, count]
    dsimp only
    simp_rw [select]
    have e (u : ℝ) : f (if u < b then 0 else count u+1) u =
        (if u < b then f 0 u else f (count u+1) u) := by split <;> rfl
    simp_rw [e]
    rcases lt_trichotomy z b with h | he | h
    · rw [ite_eq_left h]
      exact fzero.congr_of_eventuallyEq ((gt_mem_nhds h).mono fun u hu => ite_eq_left hu)
    · subst z
      rw [ite_eq_right (lt_irrefl b)]
      obtain ⟨v,s⟩ := joins 0 (by simp)
      change df 0 b = df 1 b at s
      have h0 := zero b le_rfl
      apply hasDerivAt_join
      · simpa [h0] using v
      · simpa [h0, ← s] using fzero
      · exact rest b
    · rw [ite_eq_right h.not_gt]
      exact (rest z).congr_of_eventuallyEq ((lt_mem_nhds h).mono fun u hu => ite_eq_right hu.not_gt)

end NumericalCertificates
