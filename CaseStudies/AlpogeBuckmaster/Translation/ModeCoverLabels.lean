import Auxiliary.ModeCoverLabels

namespace AlpogeBuckmaster.Translation.ModeCoverLabels

open Breakdown Breakdown.CertCell Breakdown.CertCell.TailBand
open NumericalCertificates PieceWeights
open private lookup from NumericalCertificates.Real

noncomputable section

private def scalar (x : ℝ) : Tensor R0 := fun _ => x

private def oneOutput (x : ℝ) : Tuple Tensor [R0] := .cons (scalar x) .nil

private theorem oneOutput_positive (x : ℝ) : allPositive [[]] (oneOutput x) ↔ 0 < x := by
  change ((∀ _ : Coord [], 0 < x) ∧ True) ↔ 0 < x
  exact ⟨fun h => h.1 (fun i => Fin.elim0 i), fun h => ⟨fun _ => h, trivial⟩⟩

def frequencyArgs (P frame lower ε : ℝ) : Tuple Tensor [R0,R0,R0,R0] :=
  .cons (scalar P) (.cons (scalar frame) (.cons (scalar lower) (.cons (scalar ε) .nil)))

theorem frequencyMargin_eval (P frame lower ε : ℝ) (ξ : Label) :
    (frequencyMargin ξ).eval (frequencyArgs P frame lower ε) =
      oneOutput (ε + (|frameFreq P frame ξ|-lower)) := by
  let freq := (frequency (.here : Slot [R0,R0,R0,R0] R0)
    (.next .here) ξ).eval (frequencyArgs P frame lower ε)
  change oneOutput (∑ i : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (ε + (Real.sqrt (freq i ^ 2)-lower))) = _
  have hf (i : Coord []) : freq i = frameFreq P frame ξ := by
    change (∑ _ : Coord [], ∑ _ : Coord [],
      (2 * Real.pi * (ξ.1 : ℝ) / P + frame * (ξ.2 : ℝ))) = _
    simp [frameFreq, Coord]
  simp [hf, Real.sqrt_sq_eq_abs, Coord]

theorem frequencyMargin_iff (P frame lower : ℝ) (ξ : Label) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] ((frequencyMargin ξ).eval
      (frequencyArgs P frame lower ε))) ↔ lower ≤ |frameFreq P frame ξ| := by
  simp only [frequencyMargin_eval, oneOutput_positive]
  rw [← sub_nonneg]
  simpa only [add_comm] using (nonnegative_iff_positive_slack (|frameFreq P frame ξ|-lower)).symm

private theorem harmonicWeight_eval (n : ℕ) (weight : ℕ → ℕ) (i : Expr V .int)
    (env : ∀ {k}, V k → Scalar k) (a : Fin n) (ha : i.eval env = a.val) :
    (harmonicWeight n weight i).eval env = (weight a.val : ℝ) := by
  have value (j : ℕ) :
      (δ[i, .integer j] * Expr.toReal (.integer (weight j)) : Expr V .real).eval env =
        if a.val = j then (weight j : ℝ) else 0 := by
    change ((if i.eval env - (j : ℤ) = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) *
      ((weight j : ℤ) : ℝ) = _
    rw [ha]
    by_cases e : a.val = j <;> simp [sub_eq_zero, e]
  rw [harmonicWeight, Expr.eval_sumRange, Finset.sum_eq_single_of_mem a.val (Finset.mem_range.mpr a.isLt)]
  · simp [value]
  · intro j _ hja
    simp [value, Ne.symm hja]

def harmonicArgs (amp : Fin n → ℝ) (bound ε : ℝ) :
    Tuple Tensor [vector .real n,R0,R0] :=
  .cons (fun i => amp (i 0)) (.cons (scalar bound) (.cons (scalar ε) .nil))

theorem harmonicMargin_eval (weight : ℕ → ℕ) (amp : Fin n → ℝ) (bound ε : ℝ) :
    (harmonicMargin n weight).eval (harmonicArgs amp bound ε) =
      oneOutput (ε + (bound - ∑ i : Fin n, (weight i.val : ℝ) * amp i)) := by
  let vars (u : Coord [n]) (o : Coord []) {k : Kind}
      (v : Variable [] [vector .real n] k) : Scalar k :=
    lookup o (.cons u .nil) (.cons (fun j : Coord [n] => amp (j 0)) .nil) v
  have hw (u : Coord [n]) (o : Coord []) :
      (harmonicWeight n weight (.var (.inputAxis .here 0))).eval (@vars u o) =
        (weight (u 0).val : ℝ) :=
    harmonicWeight_eval n weight _ _ (u 0) rfl
  change Tuple.cons (F := Tensor) (a := R0) (fun o => ∑ q : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
    (ε + (bound - ∑ u : Coord [n],
      (harmonicWeight n weight (.var (.inputAxis .here 0))).eval (@vars u q) * amp (u 0)))) .nil = _
  simp only [hw, sumVector]
  simp [Coord, oneOutput, vecCoord]
  rfl

theorem harmonicMargin_iff (weight : ℕ → ℕ) (amp : Fin n → ℝ) (bound : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] ((harmonicMargin n weight).eval
      (harmonicArgs amp bound ε))) ↔ (∑ i : Fin n, (weight i.val : ℝ) * amp i) ≤ bound := by
  simp only [harmonicMargin_eval, oneOutput_positive]
  rw [← sub_nonneg]
  simpa only [add_comm] using
    (nonnegative_iff_positive_slack (bound - ∑ i : Fin n, (weight i.val : ℝ) * amp i)).symm

private theorem inward_weighted (h : HarmonicBounds) (T : Finset Label) (f : Label → Space → ℝ)
    (ξ : Label) (y : Space) :
    inward h (↑T : Set Label) f ξ y =
      ∑ β ∈ h.harmonics, (inwardWeight T ξ β : ℝ) * f β y := by
  classical
  by_cases hp : ξ ∈ T <;> by_cases hn : -ξ ∈ T <;> simp only
    [inward, Finset.mem_coe, hp, hn, ite_true, ite_false, inwardWeight, backSum]
  · apply Finset.sum_congr rfl
    intro β _
    split <;> simp [*]
  · apply Finset.sum_congr rfl
    intro β _
    split <;> simp [*]
  · apply Finset.sum_congr rfl
    intro β _
    split <;> simp [*]
  · simp

private theorem outward_weighted (h : HarmonicBounds) (T : Finset Label) (f : Label → Space → ℝ)
    (ξ : Label) (y : Space) :
    outward h (↑T : Set Label) f ξ y =
      ∑ β ∈ h.harmonics, (outwardWeight T ξ β : ℝ) * f β y := by
  classical
  have forward (η : Label) :
      (@ite ℝ (η ∈ (↑T : Set Label)) (Classical.propDecidable _) 0 (fwdSum h ↑T f η y)) =
        ∑ β ∈ h.harmonics, (if η ∉ T ∧ η + β ∈ T then f β y else 0) := by
    by_cases hη : η ∈ T <;> simp [hη, fwdSum]
  rw [outward, forward ξ, forward (-ξ), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro β _
  by_cases hp : ξ ∉ T ∧ ξ + β ∈ T <;> by_cases hn : -ξ ∉ T ∧ -ξ + β ∈ T <;>
    simp [outwardWeight, hp, hn, two_mul]

def HarmonicTable.amplitudes (t : HarmonicTable n) (h : HarmonicBounds)
    (f : Label → Space → ℝ) (y : Space) (i : Fin n) : ℝ :=
  if t.label i ∈ h.harmonics then f (t.label i) y else 0

private theorem HarmonicTable.weighted_sum (t : HarmonicTable n) (h : HarmonicBounds)
    (hs : h.harmonics ⊆ t.support) (w : Label → ℕ) (f : Label → Space → ℝ) (y : Space) :
    (∑ i : Fin n, (t.weight w i.val : ℝ) * t.amplitudes h f y i) =
      ∑ β ∈ h.harmonics, (w β : ℝ) * f β y := by
  let g (β : Label) := (w β : ℝ) * (if β ∈ h.harmonics then f β y else 0)
  calc
    _ = ∑ i : Fin n, g (t.label i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [g, HarmonicTable.weight, HarmonicTable.amplitudes, i.isLt]
    _ = ∑ β ∈ t.support, g β := by
      unfold HarmonicTable.support
      exact (Finset.sum_image (fun _ _ _ _ h => t.injective h)).symm
    _ = ∑ β ∈ h.harmonics, g β := by
      symm
      apply Finset.sum_subset hs
      intro β _ hn
      simp [g, hn]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro β hβ
      simp [g, hβ]

theorem HarmonicTable.inwardMargin_iff (t : HarmonicTable n) (h : HarmonicBounds)
    (hs : h.harmonics ⊆ t.support) (T : Finset Label) (ξ : Label) (f : Label → Space → ℝ)
    (y : Space) (bound : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] ((t.inwardMargin T ξ).eval
      (harmonicArgs (t.amplitudes h f y) bound ε))) ↔ inward h ↑T f ξ y ≤ bound := by
  rw [HarmonicTable.inwardMargin, harmonicMargin_iff, t.weighted_sum h hs, ← inward_weighted]

theorem HarmonicTable.outwardMargin_iff (t : HarmonicTable n) (h : HarmonicBounds)
    (hs : h.harmonics ⊆ t.support) (T : Finset Label) (ξ : Label) (f : Label → Space → ℝ)
    (y : Space) (bound : ℝ) :
    (∀ ε : ℝ, 0 < ε → allPositive [[]] ((t.outwardMargin T ξ).eval
      (harmonicArgs (t.amplitudes h f y) bound ε))) ↔ outward h ↑T f ξ y ≤ bound := by
  rw [HarmonicTable.outwardMargin, harmonicMargin_iff, t.weighted_sum h hs, ← outward_weighted]

end

end AlpogeBuckmaster.Translation.ModeCoverLabels
