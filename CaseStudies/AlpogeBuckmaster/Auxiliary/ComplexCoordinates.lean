import Certificate.ComplexCoordinates
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
noncomputable section

namespace CoordinateEvaluation

def delta (x : ℤ) : ℤ := if x = 0 then 1 else 0

def axis (u : Coord [n]) : Fin n := u 0

def rowAxis (u : Coord [n,width]) : Fin n := u 0

def colAxis (u : Coord [n,width]) : Fin width := u 1

theorem sum_scalar {R : Type*} [AddCommMonoid R] (x : R) :
    (∑ _ : Coord [], x) = x := by simp [Coord]

def gate (i j : Fin n) : ℤ := delta ((i.val : ℤ) - j.val)

theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, delta, sub_eq_zero, Fin.ext_iff.symm]

theorem gate_cast {R : Type*} [Ring R] (i j : Fin n) :
    (gate i j : R) = if i = j then 1 else 0 := by
  rw [gate_eq]
  split <;> simp

theorem sum_gate {R : Type*} [Ring R] (f : Fin n → R) (i : Fin n) :
    (∑ j, f j * (gate i j : R)) = f i := by
  simp [gate_cast, mul_ite]

theorem sum_gate_vec {R : Type*} [Ring R] (f : Coord [n] → R) (i : Fin n) :
    (∑ j, f j * (gate i (axis j) : R)) = f (vecCoord i) := by
  rw [sumVector]
  exact sum_gate _ _

end CoordinateEvaluation

open CoordinateEvaluation

theorem optionalIndices_lower (index : Tensor (Flags n)) (j : Fin n) :
    ((optionalIndices n width).eval (.cons index .nil)).get .here (vecCoord j) =
      (index (vecCoord j) : ℝ) + 2 := by
  change (∑ u : Coord [n], ((index u + 2 : ℤ) : ℝ) * (gate j (axis u) : ℝ)) = _
  rw [sum_gate_vec]
  simp

theorem optionalIndices_upper (index : Tensor (Flags n)) (j : Fin n) :
    ((optionalIndices n width).eval (.cons index .nil)).get (.next .here) (vecCoord j) =
      (width : ℝ) - (index (vecCoord j) : ℝ) := by
  change (∑ u : Coord [n], ((Int.ofNat width - index u : ℤ) : ℝ) * (gate j (axis u) : ℝ)) = _
  rw [sum_gate_vec]
  simp

theorem coordinates_eval (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (j : Fin n) (k : Fin width) :
    ((coordinates n width).eval (.cons re (.cons im (.cons sgn .nil)))).get .here (pairCoord j k) =
      ⟨if re (vecCoord j) = (k.val : ℤ) then 1 else 0,
        sgn (vecCoord j) * (if im (vecCoord j) = (k.val : ℤ) then 1 else 0)⟩ := by
  change (∑ r : Coord [n], ∑ i : Coord [n], ∑ s : Coord [n],
    (⟨(delta (re r - k.val) : ℝ), sgn s * (delta (im i - k.val) : ℝ)⟩ : ℂ) *
      (gate j (axis r) : ℂ) * (gate j (axis i) : ℂ) * (gate j (axis s) : ℂ)) = _
  simp_rw [sum_gate_vec]

  by_cases hr : re (vecCoord j) = (k.val : ℤ) <;>
    by_cases hi : im (vecCoord j) = (k.val : ℤ) <;>
    apply Complex.ext <;> simp [delta, sub_eq_zero, hr, hi]

end
end AlpogeBuckmaster.Translation.ComplexNode
