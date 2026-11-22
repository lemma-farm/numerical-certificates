import Certificate.CellRows
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.CellRows
open NumericalCertificates

private theorem append_digit {i m k n : ℕ} (hi : i < m) (hk : k < n) : i*n+k < m*n := by
  calc
    i*n+k < i*n+n := Nat.add_lt_add_left hk _
    _ = (i+1)*n := (Nat.succ_mul ..).symm
    _ ≤ m*n := Nat.mul_le_mul_right n hi

/-- Each coefficient address is inside the witness, after the four endpoints,
including the final coefficient of the last component. -/
def coefficientAddress (tests d : ℕ) (u : Coord [tests,3,d+1,d+1]) :
    Fin (4 + tests*3*(d+1)*(d+1)) :=
  ⟨4 + ((((u 0).val*3+(u 1).val)*(d+1)+(u 2).val)*(d+1)+(u 3).val), by
    have h := append_digit (append_digit (append_digit (u 0).isLt (u 1).isLt) (u 2).isLt) (u 3).isLt
    exact Nat.add_lt_add_left h 4⟩

theorem coefficients_eval (tests d : ℕ) (src : Slot Γ (Data tests d)) (env : Tuple Tensor Γ)
    (u : Coord [tests,3,d+1,d+1]) :
    (coefficients tests d src).eval env u = env.get src (vecCoord (coefficientAddress tests d u)) := by
  let a := coefficientAddress tests d u
  let hit := vecCoord a
  let addr : ℤ := 4 + (((u 0).val*3+(u 1).val : ℤ)*(d+1)+(u 2).val)*(d+1)+(u 3).val
  have ha : addr = (a.val : ℤ) := by simp [addr, a, coefficientAddress, add_assoc]
  change (∑ j : Coord [4+tests*3*(d+1)*(d+1)], ((((if (j 0).val-addr=0 then 1 else 0 : ℤ) : ℝ) : ℂ) *
    env.get src j)) = _
  rw [ha, Finset.sum_eq_single hit]
  · simp [hit, vecCoord, a]
  · intro j _ hj
    have hne : ((j 0).val : ℤ) ≠ a.val := by
      intro e
      have he : j 0 = a := Fin.ext (by exact_mod_cast e)
      apply hj
      funext i
      exact Fin.cases he (fun t => Fin.elim0 t) i
    simp [sub_eq_zero,hne]
  · simp

end AlpogeBuckmaster.Translation.CellRows
