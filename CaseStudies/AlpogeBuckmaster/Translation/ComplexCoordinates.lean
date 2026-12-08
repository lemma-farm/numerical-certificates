import Auxiliary.ComplexCoordinates
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
open Breakdown.CertCell.Certificate (CoordinateRealification)
noncomputable section

/-- The only absent-coordinate encoding is `-1`. -/
def encodeOptional : Option (Fin width) → ℤ
  | none => -1
  | some k => k.val

def decodeOptional (width : Nat) (i : ℤ) : Option (Fin width) :=
  if h : 0 ≤ i ∧ i < width then some ⟨i.toNat, by omega⟩ else none

@[simp] theorem decodeOptional_some_iff (i : ℤ) (k : Fin width) :
    decodeOptional width i = some k ↔ i = (k.val : ℤ) := by
  unfold decodeOptional
  split
  · rename_i h
    simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    have := k.isLt
    omega

@[simp] theorem decodeOptional_encode (i : Option (Fin width)) :
    decodeOptional width (encodeOptional i) = i := by
  cases i with
  | none => simp [decodeOptional, encodeOptional]
  | some k => exact (decodeOptional_some_iff _ _).2 rfl

theorem encodeOptional_decode {width : Nat} (i : ℤ) (h : -1 ≤ i ∧ i < width) :
    encodeOptional (decodeOptional width i) = i := by
  unfold decodeOptional
  split
  · rename_i h'
    simp [encodeOptional, Int.toNat_of_nonneg h'.1]
  · rename_i h'
    simp only [encodeOptional]
    omega

theorem optionalIndices_iff (index : Tensor (Flags n)) :
    allPositive [[n],[n]] ((optionalIndices n width).eval (.cons index .nil)) ↔
      ∀ j : Fin n, -1 ≤ index (vecCoord j) ∧ index (vecCoord j) < width := by
  have pointwise (o : Tuple Tensor [Vec n, Vec n]) :
      allPositive [[n],[n]] o ↔ ∀ j : Fin n,
        0 < o.get .here (vecCoord j) ∧ 0 < o.get (.next .here) (vecCoord j) := by
    cases o with | cons lo o =>
    cases o with | cons hi o =>
    cases o
    simp only [allPositive, Tuple.get, and_true, forall_and]
    constructor
    · rintro ⟨hl, hh⟩
      exact ⟨fun j => hl (vecCoord j), fun j => hh (vecCoord j)⟩
    · rintro ⟨hl, hh⟩
      have eta (u : Coord [n]) : vecCoord (u 0) = u := by
        funext a
        exact Fin.cases rfl (fun b => Fin.elim0 b) a
      exact ⟨fun u => eta u ▸ hl (u 0), fun u => eta u ▸ hh (u 0)⟩
  rw [pointwise]
  simp_rw [optionalIndices_lower, optionalIndices_upper]
  apply forall_congr'
  intro j
  constructor
  · rintro ⟨hl, hu⟩
    have hl' : (-2 : ℝ) < (index (vecCoord j) : ℝ) := by linarith
    have hh : (-2 : ℤ) < index (vecCoord j) := by exact_mod_cast hl'
    exact ⟨Int.add_one_le_iff.mpr hh, by exact_mod_cast sub_pos.mp hu⟩
  · rintro ⟨hl, hu⟩
    have hl' : (-1 : ℝ) ≤ (index (vecCoord j) : ℝ) := by exact_mod_cast hl
    exact ⟨by linarith, sub_pos.mpr (by exact_mod_cast hu)⟩

/-- Raw optional coordinate tables, interpreted using the supplied tree indexing. -/
def decodeCoordinates (row : N ≃ Fin n) (col : M ≃ Fin width)
    (re im : Tensor (Flags n)) (sgn : Tensor (Vec n)) : CoordinateRealification N M where
  realIndex j := (decodeOptional width (re (vecCoord (row j)))).map col.symm
  imagIndex j := (decodeOptional width (im (vecCoord (row j)))).map col.symm
  imagSign j := sgn (vecCoord (row j))

theorem map_decode_apply (col : M ≃ Fin width) (i : ℤ) (k : M) :
    (decodeOptional width i).map col.symm = some k ↔ i = ((col k).val : ℤ) := by
  rw [← decodeOptional_some_iff]
  cases h : decodeOptional width i <;> simp [← col.apply_eq_iff_eq]

open Classical in
/-- The DSL coordinate matrix uses exactly the optional indices and sign of the paper matrix. -/
theorem coordinates_matrix (row : N ≃ Fin n) (col : M ≃ Fin width)
    (re im : Tensor (Flags n)) (sgn : Tensor (Vec n)) (j : N) (k : M) :
    ((coordinates n width).eval (.cons re (.cons im (.cons sgn .nil)))).get .here
      (pairCoord (row j) (col k)) = (decodeCoordinates row col re im sgn).matrix j k := by
  rw [coordinates_eval, CoordinateRealification.matrix]
  dsimp only [decodeCoordinates]
  simp only [map_decode_apply]
  by_cases hr : re (vecCoord (row j)) = ((col k).val : ℤ) <;>
    by_cases hi : im (vecCoord (row j)) = ((col k).val : ℤ) <;>
    apply Complex.ext <;> simp [hr, hi, Complex.mul_re, Complex.mul_im]

/-- Acceptance requires both optional coordinate tables to use the declared encoding. -/
def OptionalCoordinateChecks (width : Nat) (re im : Tensor (Flags n)) : Prop :=
  allPositive [[n],[n]] ((optionalIndices n width).eval (.cons re .nil)) ∧
  allPositive [[n],[n]] ((optionalIndices n width).eval (.cons im .nil))

theorem optionalCoordinateChecks_encoding (re im : Tensor (Flags n))
    (checks : OptionalCoordinateChecks width re im) (j : Fin n) :
    encodeOptional (decodeOptional width (re (vecCoord j))) = re (vecCoord j) ∧
    encodeOptional (decodeOptional width (im (vecCoord j))) = im (vecCoord j) :=
  ⟨encodeOptional_decode _ ((optionalIndices_iff _).1 checks.1 j),
    encodeOptional_decode _ ((optionalIndices_iff _).1 checks.2 j)⟩

end
end AlpogeBuckmaster.Translation.ComplexNode
