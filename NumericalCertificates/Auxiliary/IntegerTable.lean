import NumericalCertificates.DSL
import NumericalCertificates.Real
import Mathlib.Data.Nat.Digits.Lemmas

set_option autoImplicit false

namespace NumericalCertificates

/-- Signed entries encoded as low-to-high digits of a fixed radix. -/
structure IntegerTable where
  code : Nat
  base : Nat
  offset : Nat

namespace IntegerTable

private def absBound (values : List Int) : Nat :=
  values.foldl (fun bound value => max bound value.natAbs) 0

private def digits (offset : Nat) (values : List Int) : List Nat :=
  values.map (fun x => (x + (offset : Int)).toNat)

/-- Merge adjacent digit blocks with one bit shift per merge. -/
private def packDigits (bits : Nat) : Nat → List Nat → Nat
  | 0, xs => Nat.ofDigits (2 ^ bits) xs
  | _ + 1, [] => 0
  | _ + 1, [x] => x
  | depth + 1, x :: y :: xs =>
    let xs := x :: y :: xs
    let middle := xs.length / 2
    packDigits bits depth (xs.take middle) +
      (packDigits bits depth (xs.drop middle) <<< (bits * middle))

private theorem packDigits_eq (bits depth : Nat) (xs : List Nat) :
    packDigits bits depth xs = Nat.ofDigits (2 ^ bits) xs := by
  induction depth generalizing xs with
  | zero => rfl
  | succ depth ih =>
    rcases xs with _ | ⟨x, _ | ⟨y, tail⟩⟩
    · rfl
    · simp [packDigits]
    · let xs := x :: y :: tail
      let middle := xs.length / 2
      have hm : middle ≤ xs.length := Nat.div_le_self _ _
      have ht : (xs.take middle).length = middle := by simp [Nat.min_eq_left hm]
      change packDigits bits depth (xs.take middle) +
        (packDigits bits depth (xs.drop middle) <<< (bits * middle)) = _
      rw [ih, ih, Nat.shiftLeft_eq, pow_mul, Nat.mul_comm]
      have hmerge := Nat.ofDigits_append (b := 2 ^ bits) (l1 := xs.take middle) (l2 := xs.drop middle)
      rw [List.take_append_drop, ht] at hmerge
      exact hmerge.symm

/-- Pack a finite sequence with the full signed range preserved. -/
def pack (values : List Int) : IntegerTable :=
  let offset := absBound values
  let width := (2 * offset).log2 + 1
  let ds := digits offset values
  ⟨packDigits width ds.length.log2 ds, 2 ^ width, offset⟩

/-- Pack entries in the usual increasing `Fin` order. -/
def ofFn {n : Nat} (values : Fin n → Int) : IntegerTable := pack (List.ofFn values)

/-- A fixed-size DSL expression, with the table stored in its integer literals. The
index is zero-based, and the correctness theorem applies to valid table indices. -/
def lookup {V : Kind → Type} (table : IntegerTable) (i : Expr V .int) : Expr V .int :=
  .sub (.mod (.div (.integer table.code) (.powNat (.integer table.base) (.ofInt i)))
      (.integer table.base)) (.integer table.offset)

/-- Read a ratio as a real value using one lookup from each integer table. -/
def ratio {V : Kind → Type} (numerators denominators : IntegerTable) (i : Expr V .int) :
    Expr V .real :=
  .div (.toReal (numerators.lookup i)) (.toReal (denominators.lookup i))

private theorem le_fold_bound (values : List Int) (bound : Nat) :
    bound ≤ values.foldl (fun b value => max b value.natAbs) bound := by
  induction values generalizing bound with
  | nil => exact le_rfl
  | cons x xs ih => exact (le_max_left _ _).trans (ih _)

private theorem abs_le_fold_bound {values : List Int} {x : Int} (hx : x ∈ values) (bound : Nat) :
    x.natAbs ≤ values.foldl (fun b value => max b value.natAbs) bound := by
  induction values generalizing bound with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hy
    · exact (le_max_right _ _).trans (le_fold_bound _ _)
    · exact ih hy _

private theorem cast_digit {offset : Nat} {x : Int} (h : x.natAbs ≤ offset) :
    (((x + (offset : Int)).toNat : Nat) : Int) = x + (offset : Int) := by
  have hn : -x ≤ (offset : Int) := by
    have := Int.le_natAbs (a := -x)
    rw [Int.natAbs_neg] at this
    exact this.trans (Int.ofNat_le.mpr h)
  exact Int.toNat_of_nonneg (by omega)

private theorem digit_lt_base {offset : Nat} {x : Int} (h : x.natAbs ≤ offset) :
    (x + (offset : Int)).toNat < 2 ^ ((2 * offset).log2 + 1) := by
  have hz : x ≤ (offset : Int) := Int.le_natAbs.trans (Int.ofNat_le.mpr h)
  have hle : (x + (offset : Int)).toNat ≤ 2 * offset := by
    have hc := cast_digit h
    omega
  exact hle.trans_lt (Nat.lt_log2_self (n := 2 * offset))

private theorem eval_lookup {V : Kind → Type} (table : IntegerTable) (i : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) :
    (table.lookup i).eval env =
      ((table.code / table.base ^ (i.eval env).toNat % table.base : Nat) : Int) - (table.offset : Int) := by
  simp only [lookup, Expr.eval, Int.natCast_emod, Int.natCast_ediv, Nat.cast_pow]

/-- Lookups of packed lists return exactly the corresponding signed entry. -/
theorem eval_lookup_pack {V : Kind → Type} (values : List Int) (i : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (j : Fin values.length) (hj : i.eval env = (j.val : Int)) :
    ((pack values).lookup i).eval env = values[j.val] := by
  let offset := absBound values
  let ds := digits offset values
  let base : Nat := 2 ^ ((2 * offset).log2 + 1)
  have hlt : ∀ x ∈ ds, x < base := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    exact digit_lt_base (abs_le_fold_bound ha 0)
  have hi : j.val < ds.length := by simp [ds, digits]
  have hget : (ds.drop j.val).head! = ds[j.val] := by rw [List.drop_eq_getElem_cons hi]; rfl
  rw [eval_lookup, hj, Int.toNat_natCast]
  change ((packDigits ((2 * offset).log2 + 1) ds.length.log2 ds / base ^ j.val % base : Nat) : Int)
      - (offset : Int) = values[j.val]
  rw [packDigits_eq, Nat.ofDigits_div_pow_eq_ofDigits_drop j.val (Nat.two_pow_pos _) _ hlt,
    Nat.ofDigits_mod_eq_head!, hget, Nat.mod_eq_of_lt (hlt _ (List.getElem_mem hi))]
  have hentry : ds[j.val]'hi = (values[j.val] + (offset : Int)).toNat :=
    List.getElem_map (fun x => (x + (offset : Int)).toNat)
  have hbound : values[j.val].natAbs ≤ offset := abs_le_fold_bound (List.getElem_mem j.isLt) 0
  rw [hentry, cast_digit hbound]
  omega

/-- Lookups of packed functions respect the original finite indexing. -/
theorem eval_lookup_ofFn {V : Kind → Type} {n : Nat} (values : Fin n → Int) (i : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (j : Fin n) (hj : i.eval env = (j.val : Int)) :
    ((ofFn values).lookup i).eval env = values j := by
  simpa only [ofFn, List.getElem_ofFn] using
    eval_lookup_pack (List.ofFn values) i env ⟨j.val, by simp⟩ hj

/-- Two packed integer columns give the exact real quotient of their entries. -/
theorem eval_ratio_ofFn {V : Kind → Type} {n : Nat} (numerators denominators : Fin n → Int)
    (i : Expr V .int) (env : ∀ {k}, V k → Scalar k) (j : Fin n)
    (hj : i.eval env = (j.val : Int)) :
    ((ofFn numerators).ratio (ofFn denominators) i).eval env =
      (numerators j : ℝ) / (denominators j : ℝ) := by
  simp only [ratio, Expr.eval, eval_lookup_ofFn numerators i env j hj,
    eval_lookup_ofFn denominators i env j hj]

end IntegerTable
end NumericalCertificates
