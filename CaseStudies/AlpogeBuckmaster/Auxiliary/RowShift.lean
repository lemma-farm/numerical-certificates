import Certificate.RowShift
import Auxiliary.RowFamily
import Auxiliary.RadialTables

namespace AlpogeBuckmaster.Translation.RowShift
open NumericalCertificates
noncomputable section

def rowData (s : Layout n) (w : Tensor (Data s)) : Tensor (RowFamily.Data s.rows) :=
  (rowView s (.here : Slot [Data s] _)).eval (.cons w .nil)

def shiftData (s : Layout n) (w : Tensor (Data s)) : Tensor (ShiftEnclosure.Data s.shift) :=
  (shiftView s (.here : Slot [Data s] _)).eval (.cons w .nil)

attribute [local irreducible] Region.Mem

private theorem checks (s : Layout n) (w : Tensor (Data s)) (ε r z v q σ y h) :
    let rows : Tuple Tensor (RowFamily.Tests s.rows) := .cons ε (.cons r (.cons z (.cons v .nil)))
    let shifts : Tuple Tensor (ShiftEnclosure.Tests s.shift) := .cons ε (.cons q (.cons σ (.cons y (.cons h .nil))))
    let all : Tuple Tensor (Tests s) := .cons ε (.cons r (.cons z (.cons v (.cons q (.cons σ (.cons y (.cons h .nil)))))))
    (certificate s).conclusion.Mem w all ↔
      (RowFamily.certificate s.rows).conclusion.Mem (rowData s w) rows ∧
      (ShiftEnclosure.certificate s.shift).conclusion.Mem (shiftData s w) shifts := by
  dsimp only
  simp only [certificate, Region.inter_mem]
  unfold Region.Mem
  simp only [TensorMap.pipeMaps_eval]
  rfl

/-- Forget the shift queries. Any row query can be extended with zero shift seeds. -/
def rowWitness (s : Layout n) (w : (certificate s).witness) : (RowFamily.certificate s.rows).witness := by
  refine ⟨rowData s w.val, ?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs with | cons r xs =>
  cases xs with | cons z xs =>
  cases xs with | cons v xs =>
  cases xs
  intro hp
  let zero := fun _ : Coord [s.shift.chart.parameters] => (0 : ℝ)
  let origin := fun _ : Coord [3] => (0 : ℝ)
  apply ((checks s w.val ε r z v zero (fun _ => 0) origin origin).1 (w.property _ ?_)).1
  unfold Region.Mem at hp ⊢
  exact hp

/-- Forget the row queries, preserving every parameter, time and displacement seed. -/
def shiftWitness (s : Layout n) (w : (certificate s).witness) : (ShiftEnclosure.certificate s.shift).witness := by
  refine ⟨shiftData s w.val, ?_⟩
  intro xs
  cases xs with | cons ε xs =>
  cases xs with | cons q xs =>
  cases xs with | cons σ xs =>
  cases xs with | cons y xs =>
  cases xs with | cons h xs =>
  cases xs
  intro hp
  apply ((checks s w.val ε (fun _ => 0) (fun _ => 0) (fun _ => 0) q σ y h).1 (w.property _ ?_)).2
  unfold Region.Mem at hp ⊢
  exact hp

private theorem cap_lt (s : Layout n) : ScalarField.rowWeightMax.column < shiftWidth s := by
  change 30 < 31 + _ + _ + _ + _ + 1 + _ + _ + _ + _
  omega

/-- The row weight bound is exactly the rowWeightMax entry in the real scalar
table at the front of the projected shift witness, for every packed candidate. -/
theorem shared_weight_cap (s : Layout n) (w : Tensor (Data s)) :
    RowFamily.weightCap s.rows (rowData s w) =
      ShiftEnclosure.packedEntry (shiftData s w) 0 ScalarField.rowWeightMax.column := by
  let i : Fin (rowWidth s) := ⟨4*n, by dsimp [rowWidth]; omega⟩
  unfold RowFamily.weightCap RowFamily.readScalar
  rw [CellRows.endpoint_eval _ _ i]
  simp only [ShiftEnclosure.packedEntry, Nat.zero_add]
  split
  case isFalse h => exact False.elim (h (cap_lt s))
  let N := joint s + shiftWidth s
  let gate (a b : ℤ) : ℝ := ((if a-b=0 then 1 else 0 : ℤ) : ℝ)
  change (∑ u : Coord [N], ((gate (u 0).val
    (((4*n : ℕ) + (tailWidth s : ℤ)) % (rowWidth s : ℤ)) : ℝ) : ℂ) * w u).re =
    ∑ u : Coord [N], gate (u 0).val ((joint s : ℤ) +
      ((ScalarField.rowWeightMax.column : ℤ) - ScalarField.rowWeightMax.column) % (shiftWidth s : ℤ)) * (w u).re
  have rot : (((4*n : ℕ) + (tailWidth s : ℤ)) % (rowWidth s : ℤ)) = (joint s : ℤ) := by
    rw [← Nat.cast_add]
    exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast (show joint s < rowWidth s by unfold joint rowWidth; omega))
  simp only [rot, sub_self, Int.zero_emod, add_zero, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

end
end AlpogeBuckmaster.Translation.RowShift
