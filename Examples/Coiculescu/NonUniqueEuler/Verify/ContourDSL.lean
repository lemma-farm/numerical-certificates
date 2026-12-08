import NumericalCertificates.DSL
import NumericalCertificates.Real
import NonUniqueEuler.Defs.Verify.FiniteSum
import NonUniqueEuler.Verify.Geometry

/-! The contour residuals use the same sign choices and integer winding as the exact checker. -/

namespace NonUniqueEuler.Verify.ContourDSL

open NumericalCertificates
open scoped NumericalCertificates

abbrev I0 : TensorTy := ⟨.int, []⟩
abbrev R0 : TensorTy := ⟨.real, []⟩
abbrev C0 : TensorTy := ⟨.complex, []⟩
abbrev IVec (n : ℕ) : TensorTy := ⟨.int, [n]⟩

private def vecCoord {n : ℕ} (i : Fin n) : Coord [n] := Fin.cases i (fun j => Fin.elim0 j)

private theorem sumVector {n : ℕ} (f : Coord [n] → ℤ) :
    ∑ i, f i = ∑ i : Fin n, f (vecCoord i) := by
  let e : Fin n ≃ Coord [n] :=
    ⟨vecCoord, (· 0), fun _ => rfl, fun c => by
      funext a
      exact Fin.cases rfl (fun b => Fin.elim0 b) a⟩
  exact (e.sum_comp f).symm

/-- The selected component of an Evans value, with its sign required to be strict. -/
def signCheck (realAxis : Bool) : Region I0 [C0] :=
  ⟨[[]], tensorMap [s,z] =>
    letTensor margin : R0 := ∑ᵀ over [s,z] => s.toReal * (if realAxis then z.re else z.im);
    yieldTensors [margin]⟩

theorem signCheck_mem_iff (realAxis : Bool) (sign : ℤ) (z : ℂ) :
    (signCheck realAxis).Mem (fun _ => sign) (.cons (fun _ => z) .nil) ↔
      0 < (sign : ℝ) * (if realAxis then z.re else z.im) := by
  cases realAxis
  · change ((∀ _ : Coord [], 0 < (∑ _ : Coord [], ∑ _ : Coord [],
      (sign : ℝ) * z.im)) ∧ True) ↔ _
    simp [Coord]
  · change ((∀ _ : Coord [], 0 < (∑ _ : Coord [], ∑ _ : Coord [],
      (sign : ℝ) * z.re)) ∧ True) ↔ _
    simp [Coord]

/-- An allowed half-plane for a contour segment. The left half-plane uses the type-N lift. -/
inductive SegmentSign
  | right | above | below | left
  deriving DecidableEq

def SegmentSign.kind : SegmentSign → SegTy
  | .left => .N
  | _ => .P

def SegmentSign.realAxis : SegmentSign → Bool
  | .right | .left => true
  | .above | .below => false

def SegmentSign.sign : SegmentSign → ℤ
  | .right | .above => 1
  | .below | .left => -1

/-- Dot product of oriented junctions and their negative-imaginary indicators. -/
def windingCheck (n : ℕ) : Region (IVec n) [IVec n] :=
  ⟨[[]], tensorMap [orientation,ind] =>
    letTensor w : I0 := ∑ᵀ over [orientation[i] as c,ind[i] as x] => c * x;
    letTensor correct : R0 := ∑ᵀ over [w] => (δ[w - 1]).toReal;
    yieldTensors [correct]⟩

private def orientationAt (n : ℕ) (κ : ℕ → SegTy) (i : ℕ) : ℤ :=
  (if (κ (cycPrev n i)).isN then 1 else 0) - (if (κ i).isN then 1 else 0)

def orientationTensor (n : ℕ) (κ : ℕ → SegTy) : Tensor (IVec n) :=
  fun i => orientationAt n κ (i 0).val

def indicatorTensor (n : ℕ) (ind : ℕ → ℤ) : Tensor (IVec n) := fun i => ind (i 0).val

private theorem windingCheck_mem_iff_sum (n : ℕ) (c x : Tensor (IVec n)) :
    (windingCheck n).Mem c (.cons x .nil) ↔
      (∑ i : Fin n, c (vecCoord i) * x (vecCoord i)) = 1 := by
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], (((if
    (∑ i : Coord [n], ∑ j : Coord [n], c i * x j *
      (if ((i 0).val : ℤ) - (j 0).val = 0 then 1 else 0)) - 1 = 0 then 1 else 0 : ℤ) : ℝ))) ∧ True) ↔ _
  simp_rw [sumVector]
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], (((if
    (∑ i : Fin n, ∑ j : Fin n, c (vecCoord i) * x (vecCoord j) *
      (if (i.val : ℤ) - j.val = 0 then 1 else 0)) - 1 = 0 then 1 else 0 : ℤ) : ℝ))) ∧ True) ↔ _
  have hidx (i j : Fin n) : ((i.val : ℤ) - j.val = 0) ↔ i = j := by
    rw [sub_eq_zero, Int.ofNat_inj, Fin.ext_iff]
  simp [hidx, mul_ite, sub_eq_zero, Coord]
  split_ifs <;> simp_all

private theorem oriented_sum (n : ℕ) (κ : ℕ → SegTy) (ind : ℕ → ℤ) :
    (∑ i : Fin n, orientationTensor n κ (vecCoord i) * indicatorTensor n ind (vecCoord i)) =
      junctionSumC n κ ind := by
  let enter : ℕ → ℤ := fun i =>
    if (κ (cycPrev n i)).isN && !(κ i).isN then ind i else 0
  let leave : ℕ → ℤ := fun i =>
    if (κ i).isN && !(κ (cycPrev n i)).isN then ind i else 0
  have inv₁ (i : ℕ) : cycPrev n (cycNext n i) = i := by
    unfold cycPrev cycNext
    split_ifs <;> first | omega | contradiction
  have inv₂ {i : ℕ} (hi : i < n) : cycNext n (cycPrev n i) = i := by
    revert hi
    unfold cycPrev cycNext
    split_ifs <;> omega
  have hperm : (∑ i ∈ Finset.range n, enter (cycNext n i)) = ∑ i ∈ Finset.range n, enter i := by
    refine Finset.sum_nbij' (cycNext n) (cycPrev n) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      unfold cycNext
      split_ifs <;> omega
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      unfold cycPrev
      split_ifs <;> omega
    · exact fun i _ => inv₁ i
    · exact fun _ hi => inv₂ (Finset.mem_range.mp hi)
  have horient (i : ℕ) :
      ((if (κ (cycPrev n i)).isN then 1 else 0) - (if (κ i).isN then 1 else 0)) * ind i =
        enter i - leave i := by
    simp only [enter, leave]
    cases (κ i).isN <;> cases (κ (cycPrev n i)).isN <;> simp
  have hterm (i : ℕ) : junctionTerm n κ ind i = enter (cycNext n i) - leave i := by
    simp only [junctionTerm, enter, leave, inv₁]
    cases (κ i).isN <;> cases (κ (cycPrev n i)).isN <;> cases (κ (cycNext n i)).isN <;> simp
  simp only [orientationTensor, indicatorTensor, vecCoord]
  change (∑ i : Fin n,
    ((if (κ (cycPrev n i.val)).isN then 1 else 0) - (if (κ i.val).isN then 1 else 0)) * ind i.val) = _
  simp_rw [horient]
  rw [Fin.sum_univ_eq_sum_range (fun i => enter i - leave i), junctionSumC, foldl_add_range]
  simp_rw [hterm, Finset.sum_sub_distrib, hperm]

theorem windingCheck_mem_iff (n : ℕ) (κ : ℕ → SegTy) (ind : ℕ → ℤ) :
    (windingCheck n).Mem (orientationTensor n κ) (.cons (indicatorTensor n ind) .nil) ↔
      junctionSumC n κ ind = 1 := by
  rw [windingCheck_mem_iff_sum, oriented_sum]

/-- Compute the integer dot product in `windingCheck` directly. -/
def windingCheckBool (n : ℕ) (κ : ℕ → SegTy) (ind : ℕ → ℤ) : Bool :=
  decide ((List.range n).foldl (fun acc i => acc + orientationAt n κ i * ind i) 0 = 1)

theorem windingCheckBool_eq (n : ℕ) (κ : ℕ → SegTy) (ind : ℕ → ℤ) :
    windingCheckBool n κ ind = decide (junctionSumC n κ ind = 1) := by
  have hs := oriented_sum n κ ind
  change (∑ i : Fin n, orientationAt n κ i.val * ind i.val) = _ at hs
  rw [Fin.sum_univ_eq_sum_range (fun i => orientationAt n κ i * ind i)] at hs
  rw [windingCheckBool, foldl_add_range, hs]

theorem windingCheckBool_sound {n : ℕ} {κ : ℕ → SegTy} {ind : ℕ → ℤ}
    (h : windingCheckBool n κ ind = true) :
    (windingCheck n).Mem (orientationTensor n κ) (.cons (indicatorTensor n ind) .nil) :=
  (windingCheck_mem_iff n κ ind).mpr (of_decide_eq_true (windingCheckBool_eq n κ ind ▸ h))

end NonUniqueEuler.Verify.ContourDSL
