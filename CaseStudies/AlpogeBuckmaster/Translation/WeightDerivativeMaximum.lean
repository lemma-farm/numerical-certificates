import Certificate.WeightDerivativeMaximum
import NumericalCertificates.Auxiliary
import Mathlib.Basic.NNReal.Basic
import Batteries.Tactic.OpenPrivate

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates
open scoped NNReal
open private maxRows from Certificate.WeightDerivativeMaximum

private theorem max_formula (a b : ℝ) : (a+b+Real.sqrt ((a-b)^2))/2 = max a b := by
  rw [Real.sqrt_sq_eq_abs]
  rcases le_total a b with h | h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

theorem maxScalarMaps_eval (maps : List (TensorMap Γ [R0])) (env : Tuple Tensor Γ)
    (u : Coord []) :
    ((maxScalarMaps maps).eval env).get .here u =
      maps.foldr (fun f a => max ((f.eval env).get .here u) a) 0 := by
  induction maps with
  | nil => rfl
  | cons f fs ih =>
    rw [maxScalarMaps,TensorMap.pipeMaps_eval,TensorMap.pairMaps_eval]
    let a := (f.eval env).get .here
    let b := ((maxScalarMaps fs).eval env).get .here
    have singleton (o : Coord []) : o = u := by
      funext j
      exact Fin.elim0 j
    have tuple (v : Tuple Tensor [R0]) : v = .cons (v.get .here) .nil := by
      cases v with | cons h tail => cases tail; rfl
    rw [tuple (f.eval env),tuple ((maxScalarMaps fs).eval env)]
    change (∑ p : Coord [], ∑ q : Coord [], (a p+b q+Real.sqrt ((a p-b q)^2))/2) = _
    simp only [max_formula, singleton, a, b, ih, List.foldr_cons]
    simp [Coord]

/-- The scalar fold is the nonnegative supremum over the same finite support. -/
theorem foldr_max_toNNReal {α : Type*} [DecidableEq α] (xs : List α) (f : α → ℝ) :
    xs.foldr (fun i a => max (f i) a) 0 =
      (↑(xs.toFinset.sup (fun i => (f i).toNNReal) : ℝ≥0) : ℝ) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons, List.toFinset_cons, Finset.sup_insert, ih]
    let z : ℝ≥0 := xs.toFinset.sup (fun i => (f i).toNNReal)
    change max (f x) (z : ℝ) = max ((f x).toNNReal : ℝ) (z : ℝ)
    rw [Real.coe_toNNReal', max_assoc, max_eq_right z.coe_nonneg]

theorem foldr_max_masked_toNNReal {α : Type*} [DecidableEq α] (xs : List α)
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    xs.foldr (fun i a => max (if p i then f i else 0) a) 0 =
      (↑((xs.toFinset.filter p).sup (fun i => (f i).toNNReal) : ℝ≥0) : ℝ) := by
  rw [foldr_max_toNNReal]
  have h (i : α) : (if p i then f i else 0).toNNReal =
      if p i then (f i).toNNReal else (⊥ : ℝ≥0) := by
    by_cases hi : p i <;> simp [hi]
  simp_rw [h]
  rw [Finset.sup_ite]
  simp

end AlpogeBuckmaster.Translation.WeightEnclosure
