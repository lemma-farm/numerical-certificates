import NonUniqueEuler.Verify.ContourDSL

/-! NumericalCertificates contracts for strict contour signs and the integer winding count. -/

namespace NonUniqueEuler.Verify.Contract.Contour

open NumericalCertificates ContourDSL
open scoped NumericalCertificates

/-- The selected bound of a closed interval must have the prescribed strict sign. -/
def boxSign (s : SegmentSign) : Certificate C0 [] where
  premise := ⟨[], tensorMap [_bounds] => yieldTensors []⟩
  conclusion := ⟨[[]], tensorMap [bounds] =>
    letTensor margin : R0 := ∑ᵀ over [bounds] =>
      if s.sign = 1 then bounds.re else -bounds.im;
    yieldTensors [margin]⟩

def boxData (lo hi : ℝ) : Tensor C0 := fun _ => ⟨lo, hi⟩

def component (s : SegmentSign) (z : ℂ) : ℝ := if s.realAxis then z.re else z.im

def signedBound (s : SegmentSign) (lo hi : ℝ) : ℝ := if s.sign = 1 then lo else -hi

theorem boxSign_mem_iff (s : SegmentSign) (lo hi : ℝ) :
    (boxSign s).conclusion.Mem (boxData lo hi) .nil ↔ 0 < signedBound s lo hi := by
  by_cases h : s.sign = 1
  · simp only [boxSign, signedBound, h, ite_true]
    change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], lo) ∧ True) ↔ _
    simp [Coord]
  · simp only [boxSign, signedBound, h, ite_false]
    change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], -hi) ∧ True) ↔ _
    simp [Coord]

/-- The supplied witness proves the strict sign on the whole closed interval. -/
theorem boxSign_sound {s : SegmentSign} {lo hi : ℝ}
    (h : (boxSign s).conclusion.Mem (boxData lo hi) .nil)
    {z : ℂ} (hlo : lo ≤ component s z) (hhi : component s z ≤ hi) :
    (signCheck s.realAxis).Mem (fun _ => s.sign) (.cons (fun _ => z) .nil) := by
  have hm := (boxSign_mem_iff s lo hi).mp h
  rw [signCheck_mem_iff]
  change 0 < (s.sign : ℝ) * component s z
  cases s <;> simp [SegmentSign.sign, signedBound] at hm ⊢ <;> linarith

theorem boxSign_valid {s : SegmentSign} {lo hi : ℝ}
    (h : (boxSign s).conclusion.Mem (boxData lo hi) .nil) : (boxSign s).Valid := by
  refine ⟨boxData lo hi, ?_⟩
  rintro ⟨⟩ _
  exact h

abbrev WindingData (n : ℕ) : TensorTy := ⟨.int, [n, 2]⟩

/-- Each row contains an orientation and a negative-imaginary indicator. -/
def windingOne (n : ℕ) : Certificate (WindingData n) [] where
  premise := ⟨[], tensorMap [_rows] => yieldTensors []⟩
  conclusion := ⟨[[]], tensorMap [rows] =>
    letTensor w : I0 := ∑ᵀ over [rows[i,a] as s, rows[i,b] as x] =>
      s * x * δ[a, 0] * δ[b, 1];
    letTensor accepted : R0 := ∑ᵀ over [w] => (δ[w - 1]).toReal;
    yieldTensors [accepted]⟩

private def coord1 {n : ℕ} (i : Fin n) : Coord [n] := Fin.cases i (fun j => Fin.elim0 j)

def windingData (n : ℕ) (kind : ℕ → SegTy) (ind : ℕ → ℤ) : Tensor (WindingData n) :=
  fun i => if (show Fin 2 from i 1) = 0 then orientationTensor n kind (coord1 (i 0))
    else ind (i 0).val

private def pairCoord {n : ℕ} (i : Fin n) (j : Fin 2) : Coord [n, 2] :=
  Fin.cases i (Fin.cases j (fun k => Fin.elim0 k))

private theorem sumRows {n : ℕ} (f : Coord [n, 2] → ℤ) :
    ∑ i, f i = ∑ i : Fin n, ∑ j : Fin 2, f (pairCoord i j) := by
  let e : Fin n × Fin 2 ≃ Coord [n, 2] :=
    ⟨fun (i, j) => pairCoord i j, fun u => (u 0, u 1), fun _ => rfl, fun c => by
      funext a
      exact Fin.cases rfl (Fin.cases rfl (fun b => Fin.elim0 b)) a⟩
  rw [← e.sum_comp]
  exact Fintype.sum_prod_type _

set_option maxHeartbeats 1000000 in
private theorem windingOne_eval (n : ℕ) (v : Tensor (WindingData n)) :
    (windingOne n).conclusion.Mem v .nil ↔
      (∑ i : Fin n, v (pairCoord i 0) * v (pairCoord i 1)) = 1 := by
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], (((if
    (∑ a : Coord [n,2], ∑ b : Coord [n,2], v a * v b *
      (if ((a 1).val : ℤ) - 0 = 0 then 1 else 0) * (if ((b 1).val : ℤ) - 1 = 0 then 1 else 0) *
      (if ((a 0).val : ℤ) - (b 0).val = 0 then 1 else 0)) - 1 = 0 then 1 else 0 : ℤ) : ℝ))) ∧ True) ↔ _
  simp_rw [sumRows]
  change ((∀ _ : Coord [], 0 < ∑ _ : Coord [], (((if
    (∑ i : Fin n, ∑ a : Fin 2, ∑ j : Fin n, ∑ b : Fin 2,
      v (pairCoord i a) * v (pairCoord j b) *
      (if (a.val : ℤ) - 0 = 0 then 1 else 0) * (if (b.val : ℤ) - 1 = 0 then 1 else 0) *
      (if (i.val : ℤ) - j.val = 0 then 1 else 0)) - 1 = 0 then 1 else 0 : ℤ) : ℝ))) ∧ True) ↔ _
  have he {k : Nat} (i j : Fin k) : ((i.val : ℤ) = j.val) ↔ i = j := by
    rw [Int.ofNat_inj, Fin.ext_iff]
  have hb (b : Fin 2) : (b.val : ℤ) = 1 ↔ b = 1 := he b 1
  simp only [sub_eq_zero]
  simp [he, hb, mul_ite, Coord]
  split_ifs <;> simp_all

theorem windingOne_mem_iff (n : ℕ) (kind : ℕ → SegTy) (ind : ℕ → ℤ) :
    (windingOne n).conclusion.Mem (windingData n kind ind) .nil ↔
      junctionSumC n kind ind = 1 := by
  rw [windingOne_eval]
  have h := windingCheckBool_eq n kind ind
  rw [windingCheckBool, foldl_add_range] at h
  have hn := Bool.eq_iff_iff.mp h
  simp only [decide_eq_true_eq] at hn
  have h0 (i : Fin n) : windingData n kind ind (pairCoord i 0) =
      orientationTensor n kind (coord1 i) := by rfl
  have h1 (i : Fin n) : windingData n kind ind (pairCoord i 1) = ind i.val := by rfl
  simp only [h0, h1]
  change (∑ i : Fin n,
    ((if (kind (cycPrev n i.val)).isN then 1 else 0) - (if (kind i.val).isN then 1 else 0)) *
      ind i.val) = 1 ↔ _
  rw [Fin.sum_univ_eq_sum_range
    (fun i => ((if (kind (cycPrev n i)).isN then 1 else 0) - (if (kind i).isN then 1 else 0)) * ind i)]
  exact hn

theorem windingOne_valid {n : ℕ} {kind : ℕ → SegTy} {ind : ℕ → ℤ}
    (h : junctionSumC n kind ind = 1) : (windingOne n).Valid := by
  refine ⟨windingData n kind ind, ?_⟩
  rintro ⟨⟩ _
  exact (windingOne_mem_iff n kind ind).mpr h

end NonUniqueEuler.Verify.Contract.Contour
