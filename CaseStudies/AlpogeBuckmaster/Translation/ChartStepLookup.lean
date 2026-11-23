import Certificate.ChartStepLookup
import NumericalCertificates.Auxiliary
import PaperDefinitions
import Mathlib.Data.List.OfFn

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode
open Breakdown.CellCert.GivenFields (cellIndex)
noncomputable section

/-- Read the stored matrix at natural indices with zero extension. -/
def stepMatrixValue (M : Tensor (Mat nt nx)) (i j : ℕ) : ℝ :=
  if hi : i < nt then if hj : j < nx then M (pairCoord ⟨i,hi⟩ ⟨j,hj⟩) else 0 else 0

private def zeroMask (d : ℝ) : ℝ := 1-d/d

private theorem zeroMask_eq (d : ℝ) : zeroMask d = if d = 0 then 1 else 0 := by
  by_cases h : d = 0 <;> simp [zeroMask, h]

private theorem leMask_eq (b u : ℝ) :
    zeroMask (Real.sqrt ((u-b)^2)-(u-b)) = if b ≤ u then 1 else 0 := by
  simp only [zeroMask_eq, Real.sqrt_sq_eq_abs, sub_eq_zero, abs_eq_self, sub_nonneg]

private def interiorMask (n j : ℕ) : ℝ :=
  (1-((if (j : ℤ) - 0 = 0 then 1 else 0 : ℤ) : ℝ)) *
    (1-((if (j : ℤ) - n = 0 then 1 else 0 : ℤ) : ℝ))

private theorem interiorMask_eq (n j : ℕ) :
    interiorMask n j = if j = 0 ∨ j = n then 0 else 1 := by
  by_cases h0 : j = 0 <;> by_cases hn : j = n <;> simp [interiorMask, sub_eq_zero, h0, hn]

private theorem count_ofFn (k : Fin n → ℝ) (u : ℝ) :
    (∑ i : Fin n, if k i ≤ u then (1 : ℝ) else 0) =
      (((List.ofFn k).filter (fun b => decide (b ≤ u))).length : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, ih (fun i => k i.succ)]
    by_cases h : k 0 ≤ u <;> simp [h, add_comm]

private theorem count_interior (k : Fin (n+1) → ℝ) (u : ℝ) :
    (∑ j : Fin (n+1), interiorMask n j.val * (if k j ≤ u then 1 else 0)) =
      (cellIndex (List.ofFn k) u : ℝ) := by
  cases n with
  | zero => simp [cellIndex, interiorMask_eq, List.ofFn_succ]
  | succ n =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    unfold cellIndex
    rw [List.ofFn_succ]
    change _ = (((List.ofFn (fun j : Fin (n+1) => k j.succ)).dropLast.filter _).length : ℝ)
    rw [List.ofFn_succ_last, List.dropLast_concat, ← count_ofFn]
    simp only [interiorMask_eq, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last,
      Nat.succ_ne_zero, true_or, or_true, ite_true, zero_mul, add_zero, zero_add, false_or]
    apply Finset.sum_congr rfl
    intro j _
    have h : j.val ≠ n := j.isLt.ne
    simp [h]

private theorem sum_scalar (f : Coord [] → ℝ) (o : Coord []) : ∑ p, f p = f o := by
  apply Finset.sum_eq_single o
  · intro p _ h
    exact (h (funext fun i => Fin.elim0 i)).elim
  · exact fun h => (h (Finset.mem_univ o)).elim

private theorem stepIndex_eval (k : Slot Γ (Vec (n+1))) (u : Slot Γ R0)
    (env : Tuple Tensor Γ) (o : Coord []) :
    (stepIndex n k u).eval env o =
      (cellIndex (List.ofFn (env.get k ∘ vecCoord)) (env.get u o) : ℝ) := by
  change (∑ j : Coord [n+1], ∑ p : Coord [], interiorMask n (j 0).val *
    zeroMask (Real.sqrt ((env.get u p - env.get k j)^2) - (env.get u p - env.get k j))) = _
  rw [sumVector]
  simp only [sum_scalar _ o, leMask_eq]
  exact count_interior (env.get k ∘ vecCoord) (env.get u o)

private theorem matrixMask (M : Tensor (Mat nt nx)) (i j : ℕ) :
    (∑ p : Fin nt, ∑ q : Fin nx, zeroMask ((p.val : ℝ)-i) * zeroMask ((q.val : ℝ)-j) *
      M (pairCoord p q)) = stepMatrixValue M i j := by
  have mask {n : ℕ} (a : Fin n) (b : ℕ) :
      zeroMask ((a.val : ℝ)-b) = if a.val = b then 1 else 0 := by
    simp only [zeroMask_eq, sub_eq_zero, Nat.cast_inj]
  simp only [mask, ite_mul, one_mul, zero_mul]
  by_cases hi : i < nt
  · let p : Fin nt := ⟨i,hi⟩
    simp only [stepMatrixValue, hi, dite_true]
    have eq (a : Fin nt) : a.val = i ↔ a = p := by
      change a.val = p.val ↔ a = p
      exact Fin.ext_iff.symm
    simp only [eq]
    by_cases hj : j < nx
    · let q : Fin nx := ⟨j,hj⟩
      have eq' (a : Fin nx) : a.val = j ↔ a = q := by
        change a.val = q.val ↔ a = q
        exact Fin.ext_iff.symm
      simp [eq', hj, q, p]
    · have miss (a : Fin nx) : a.val ≠ j := fun eq => hj (eq ▸ a.isLt)
      simp [miss, hj]
  · have miss (a : Fin nt) : a.val ≠ i := fun eq => hi (eq ▸ a.isLt)
    simp [miss, hi, stepMatrixValue]

set_option maxHeartbeats 400000 in
/-- The DSL lookup agrees with the paper's selector for every pair of knot
vectors, including repeated knots and empty cell tables. -/
theorem stepLookup_eval (tk : Tensor (Vec (nt+1))) (xk : Tensor (Vec (nx+1)))
    (M : Tensor (Mat nt nx)) (u v : ℝ) (o : Coord []) :
    ((stepLookup nt nx).eval
      (.cons tk (.cons xk (.cons M (.cons (fun _ => u) (.cons (fun _ => v) .nil)))))).get .here o =
      stepMatrixValue M (cellIndex (List.ofFn (tk ∘ vecCoord)) u)
        (cellIndex (List.ofFn (xk ∘ vecCoord)) v) := by
  let env : Tuple Tensor [Vec (nt+1), Vec (nx+1), Mat nt nx, R0, R0] :=
    .cons tk (.cons xk (.cons M (.cons (fun _ => u) (.cons (fun _ => v) .nil))))
  let ti := (stepIndex nt .here (.next (.next (.next .here)))).eval env
  let xi := (stepIndex nx (.next (.next .here))
    (.next (.next (.next (.next (.next .here)))))).eval (.cons ti env)
  change (∑ p : Coord [nt,nx], ∑ a : Coord [], ∑ b : Coord [],
    zeroMask (((p 0).val : ℝ)-ti a) * zeroMask (((p 1).val : ℝ)-xi b) * M p) = _
  rw [sumMatrix]
  have ht (a : Coord []) : ti a = (cellIndex (List.ofFn (tk ∘ vecCoord)) u : ℝ) :=
    stepIndex_eval _ _ env a
  have hx (a : Coord []) : xi a = (cellIndex (List.ofFn (xk ∘ vecCoord)) v : ℝ) :=
    stepIndex_eval _ _ (.cons ti env) a
  simp only [ht, hx, sum_scalar _ o]
  exact matrixMask _ _ _

end
end AlpogeBuckmaster.Translation.WeightEnclosure
