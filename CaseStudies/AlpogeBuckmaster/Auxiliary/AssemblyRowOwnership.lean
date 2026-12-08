import Certificate.AssemblyRowOwnership
import Auxiliary.TreePivot

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode
noncomputable section

private def gate (a b : ℤ) : ℝ := ((if a - b = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (a b : ℤ) : gate a b = if a = b then 1 else 0 := by
  by_cases h : a = b <;> simp [gate, sub_eq_zero, h]

private theorem gate_fin (a b : Fin n) : gate a.val b.val = if a = b then 1 else 0 := by
  simp [gate_eq, Fin.ext_iff.symm]

private theorem select (a : Tensor (Vec n)) (i : Fin n) :
    (∑ u : Coord [n], (a u) * gate i.val (u 0).val) = a (vecCoord i) := by
  rw [sumVector]
  change (∑ j : Fin n, a (vecCoord j) * gate i.val j.val) = _
  simp [gate_fin, mul_ite]

private theorem select_slack (a : Tensor (Vec n)) (i : Fin n) (ε : ℝ) :
    (∑ u : Coord [n], ∑ _ : Coord [], (ε - (a u - 1)^2) * gate i.val (u 0).val) =
      ε - (a (vecCoord i) - 1)^2 := by
  simpa [Coord] using
    select (fun u => ε - (a u - 1)^2) i

private theorem row_check (a : Tensor (Flags rows)) (b : Tensor (Flags tests)) (ε : ℝ)
    (i : Fin rows) :
    ((ownership rows tests).eval (.cons a (.cons b (.cons (fun _ => ε) .nil)))).get .here (vecCoord i) =
      ε - ((∑ t : Fin tests, gate (a (vecCoord i)) (b (vecCoord t))) - 1)^2 := by
  let c : Tensor (Vec rows) := fun u => ∑ v : Coord [rows], ∑ w : Coord [tests],
    gate (a v) (b w) * gate (u 0).val (v 0).val
  change (∑ u : Coord [rows], ∑ _ : Coord [], (ε - (c u - 1)^2) * gate i.val (u 0).val) = _
  rw [select_slack]
  congr 3
  unfold c
  simp_rw [sumVector]
  change (∑ j : Fin rows, ∑ t : Fin tests,
    gate (a (vecCoord j)) (b (vecCoord t)) * gate i.val j.val) = _
  simp [gate_fin, mul_ite]

private theorem test_check (a : Tensor (Flags rows)) (b : Tensor (Flags tests)) (ε : ℝ)
    (t : Fin tests) :
    ((ownership rows tests).eval (.cons a (.cons b (.cons (fun _ => ε) .nil)))).get
      (.next .here) (vecCoord t) =
      ε - ((∑ i : Fin rows, gate (a (vecCoord i)) (b (vecCoord t))) - 1)^2 := by
  let c : Tensor (Vec tests) := fun u => ∑ v : Coord [rows], ∑ w : Coord [tests],
    gate (a v) (b w) * gate (u 0).val (w 0).val
  change (∑ u : Coord [tests], ∑ _ : Coord [], (ε - (c u - 1)^2) * gate t.val (u 0).val) = _
  rw [select_slack]
  congr 3
  unfold c
  simp_rw [sumVector]
  change (∑ i : Fin rows, ∑ s : Fin tests,
    gate (a (vecCoord i)) (b (vecCoord s)) * gate t.val s.val) = _
  simp [gate_fin, mul_ite]

def OwnershipChecks (a : Tensor (Flags rows)) (b : Tensor (Flags tests)) : Prop :=
  ∀ ε > 0, allPositive [[rows], [tests]]
    ((ownership rows tests).eval (.cons a (.cons b (.cons (fun _ => ε) .nil))))

private theorem unique_match (p : Fin n → Prop) [DecidablePred p]
    (h : (∑ i, if p i then (1 : ℝ) else 0) = 1) : ∃! i, p i := by
  have hc : (Finset.univ.filter p).card = 1 := by
    exact_mod_cast (show ((Finset.univ.filter p).card : ℝ) = 1 by simpa using h)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
  refine ⟨i, ?_, fun j hj => ?_⟩
  · have : i ∈ Finset.univ.filter p := hi.symm ▸ Finset.mem_singleton_self i
    simpa using this
  · have : j ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    simpa [hi] using this

private theorem count_eq_one {x : ℝ} (h : ∀ ε > 0, 0 < ε - (x - 1)^2) : x = 1 := by
  have hsq : 0 ≤ -((x - 1)^2) := (nonnegative_iff_positive_slack _).mpr fun ε hε => by
    simpa only [add_comm ε, sub_eq_add_neg] using h ε hε
  have zero : (x - 1)^2 = 0 := le_antisymm (neg_nonneg.mp hsq) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp zero)

variable {a : Tensor (Flags rows)} {b : Tensor (Flags tests)}

theorem OwnershipChecks.row (h : OwnershipChecks a b) (i : Fin rows) :
    ∃! t : Fin tests, a (vecCoord i) = b (vecCoord t) := by
  apply unique_match
  simp_rw [← gate_eq]
  apply count_eq_one
  intro ε hε
  have pass := (h ε hε).1 (vecCoord i)
  change 0 < ((ownership rows tests).eval
    (.cons a (.cons b (.cons (fun _ => ε) .nil)))).get .here (vecCoord i) at pass
  rwa [row_check] at pass

theorem OwnershipChecks.test (h : OwnershipChecks a b) (t : Fin tests) :
    ∃! i : Fin rows, a (vecCoord i) = b (vecCoord t) := by
  apply unique_match
  simp_rw [← gate_eq]
  apply count_eq_one
  intro ε hε
  have pass := (h ε hε).2.1 (vecCoord t)
  change 0 < ((ownership rows tests).eval
    (.cons a (.cons b (.cons (fun _ => ε) .nil)))).get (.next .here) (vecCoord t) at pass
  rwa [test_check] at pass

end
end AlpogeBuckmaster.Translation.AssemblyRows
