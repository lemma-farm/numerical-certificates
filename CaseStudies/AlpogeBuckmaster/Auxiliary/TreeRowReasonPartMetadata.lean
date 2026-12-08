import Certificate.TreeRowReasonPartMetadata
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.TreeRowReason
open NumericalCertificates RealNode
noncomputable section

private def indicator (a : ℤ) : ℝ := ((if a = 0 then 1 else 0 : ℤ) : ℝ)

private theorem indicator_eq (a : ℤ) : indicator a = if a = 0 then 1 else 0 := by
  by_cases h : a = 0 <;> simp [indicator, h]

private def gate (a b : Fin n) : ℝ := indicator ((a.val : ℤ) - b.val)

private theorem gate_eq (a b : Fin n) : gate a b = if a = b then 1 else 0 := by
  simp [gate, indicator_eq, sub_eq_zero, Fin.ext_iff.symm]

theorem metadataEqual_eval (gap : Tensor (Flags n)) (k : Fin n) :
    ((metadataEqual n).eval (.cons gap .nil)).get .here (vecCoord k) =
      if gap (vecCoord k) = 0 then 1 else 0 := by
  change (∑ x : Coord [n], indicator (gap x) * gate k (x 0)) = _
  rw [sumVector]
  change (∑ i : Fin n, indicator (gap (vecCoord i)) * gate k i) = _
  simp [gate_eq, indicator_eq, mul_ite]

theorem metadataMismatch_eval (gap : Tensor (Flags n)) (o : Coord []) :
    ((metadataMismatch n).eval (.cons gap .nil)).get .here o =
      ∑ i : Fin n, if gap (vecCoord i) = 0 then 0 else 1 := by
  change (∑ x : Coord [n], (1 - indicator (gap x))) = _
  rw [sumVector]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : gap (vecCoord i) = 0 <;> simp [indicator_eq, h]

def MetadataEqualChecks (gap : Tensor (Flags n)) : Prop :=
  ∀ i : Fin n, 0 < ((metadataEqual n).eval (.cons gap .nil)).get .here (vecCoord i)

theorem metadataEqualChecks_iff (gap : Tensor (Flags n)) :
    MetadataEqualChecks gap ↔ ∀ i : Fin n, gap (vecCoord i) = 0 := by
  constructor
  · intro checks i
    have positive := checks i
    rw [metadataEqual_eval] at positive
    by_contra different
    simp [different] at positive
  · intro equal i
    rw [metadataEqual_eval, ite_eq_left (equal i)]
    exact zero_lt_one

def MetadataMismatchChecks (gap : Tensor (Flags n)) : Prop :=
  0 < ((metadataMismatch n).eval (.cons gap .nil)).get .here (fun i => Fin.elim0 i)

theorem metadataMismatchChecks_iff (gap : Tensor (Flags n)) :
    MetadataMismatchChecks gap ↔ ¬ (∀ i : Fin n, gap (vecCoord i) = 0) := by
  rw [MetadataMismatchChecks, metadataMismatch_eval]
  constructor
  · intro positive equal
    simp [equal] at positive
  · intro mismatch
    obtain ⟨i, hi⟩ := not_forall.mp mismatch
    have single : (if gap (vecCoord i) = 0 then 0 else (1 : ℝ)) ≤
        ∑ j : Fin n, if gap (vecCoord j) = 0 then 0 else 1 :=
      Finset.single_le_sum (f := fun j => if gap (vecCoord j) = 0 then (0 : ℝ) else 1)
        (fun j _ => by split <;> simp) (Finset.mem_univ i)
    exact zero_lt_one.trans_le (by simpa only [ite_eq_right hi] using single)

end
end AlpogeBuckmaster.Translation.TreeRowReason
