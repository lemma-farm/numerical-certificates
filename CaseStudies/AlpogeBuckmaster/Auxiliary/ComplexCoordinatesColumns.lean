import Certificate.ComplexNode
import NumericalCertificates.Auxiliary

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode
noncomputable section

private def gate (a b : ℤ) : ℤ := if a - b = 0 then 1 else 0

private theorem gate_eq (a b : ℤ) : gate a b = if a = b then 1 else 0 := by
  simp [gate, sub_eq_zero]

private theorem gate_fin (i j : Fin n) : gate i.val j.val = if i = j then 1 else 0 := by
  simp [gate_eq, Fin.ext_iff.symm]

private theorem gate_real (a b : ℤ) : (gate a b : ℝ) = if a = b then 1 else 0 := by
  simp [gate_eq, apply_ite]

private theorem gate_real_fin (i j : Fin n) : (gate i.val j.val : ℝ) = if i = j then 1 else 0 := by
  simp [gate_fin, apply_ite]

private theorem gate_complex_fin (i j : Fin n) :
    ((gate i.val j.val : ℝ) : ℂ) = if i = j then 1 else 0 := by
  simp [gate_real_fin, apply_ite]

private theorem sum_scalar {M : Type*} [AddCommMonoid M] (a : M) : (∑ _ : Coord [], a) = a := by
  simp [Coord]

private def projection (coords : Tensor (CMat n width)) (columns : Tensor (CMat n neg))
    (o : Coord [width,neg]) : ℂ :=
  ∑ u : Coord [n,width], ∑ v : Coord [n,neg],
    (⟨(coords u).re, -(coords u).im⟩ : ℂ) * columns v *
      ((gate (o 0).val (u 1).val : ℝ) : ℂ) * ((gate (u 0).val (v 0).val : ℝ) : ℂ) *
      ((gate (o 1).val (v 1).val : ℝ) : ℂ)

private theorem projection_eval (coords : Tensor (CMat n width)) (columns : Tensor (CMat n neg))
    (i : Fin width) (c : Fin neg) :
    projection coords columns (pairCoord i c) =
      ∑ j : Fin n, star (coords (pairCoord j i)) * columns (pairCoord j c) := by
  unfold projection
  simp_rw [sumMatrix]
  change (∑ j : Fin n, ∑ k : Fin width, ∑ l : Fin n, ∑ d : Fin neg,
    star (coords (pairCoord j k)) * columns (pairCoord l d) *
      ((gate i.val k.val : ℝ) : ℂ) * ((gate j.val l.val : ℝ) : ℂ) *
      ((gate c.val d.val : ℝ) : ℂ)) = _
  simp only [gate_complex_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem projectionPart_eval (coords : Tensor (CMat n width)) (columns : Tensor (CMat n neg))
    (factor : ℝ) (part : ℂ → ℝ) (i : Fin width) (c : Fin neg) :
    (∑ u : Coord [width,neg],
      Real.sqrt factor * part (projection coords columns u) * (gate i.val (u 0).val : ℝ) *
        (gate c.val (u 1).val : ℝ)) =
      Real.sqrt factor * part (∑ j : Fin n, star (coords (pairCoord j i)) * columns (pairCoord j c)) := by
  rw [sumMatrix]
  change (∑ k : Fin width, ∑ d : Fin neg,
    Real.sqrt factor * part (projection coords columns (pairCoord k d)) * (gate i.val k.val : ℝ) *
      (gate c.val d.val : ℝ)) = _
  simp [gate_real_fin, mul_ite, projection_eval]

def realColumnArgs (coords : Tensor (CMat n width)) (columns : Tensor (CMat n neg)) (factor : ℝ) :
    Tuple Tensor [CMat n width, CMat n neg, R0] :=
  .cons coords (.cons columns (.cons (fun _ => factor) .nil))

theorem realColumns_re (coords : Tensor (CMat n width)) (columns : Tensor (CMat n neg))
    (factor : ℝ) (i : Fin width) (c : Fin neg) :
    ((realColumns n width neg).eval (realColumnArgs coords columns factor)).get .here (pairCoord i c) =
      Real.sqrt factor * (∑ j : Fin n, star (coords (pairCoord j i)) * columns (pairCoord j c)).re := by
  change (∑ u : Coord [width,neg], ∑ _ : Coord [],
    Real.sqrt factor * (projection coords columns u).re * (gate i.val (u 0).val : ℝ) *
      (gate c.val (u 1).val : ℝ)) = _
  simpa only [sum_scalar]
    using projectionPart_eval coords columns factor Complex.re i c

theorem realColumns_im (coords : Tensor (CMat n width)) (columns : Tensor (CMat n neg))
    (factor : ℝ) (i : Fin width) (c : Fin neg) :
    ((realColumns n width neg).eval (realColumnArgs coords columns factor)).get (.next .here) (pairCoord i c) =
      Real.sqrt factor * (∑ j : Fin n, star (coords (pairCoord j i)) * columns (pairCoord j c)).im := by
  change (∑ u : Coord [width,neg], ∑ _ : Coord [],
    Real.sqrt factor * (projection coords columns u).im * (gate i.val (u 0).val : ℝ) *
      (gate c.val (u 1).val : ℝ)) = _
  simpa only [sum_scalar]
    using projectionPart_eval coords columns factor Complex.im i c

structure ColumnPlacementTables (width neg cols : Nat) where
  placeRe : Tensor (Flags neg)
  placeIm : Tensor (Flags neg)
  owner : Tensor (Flags cols)
  columns : Tensor (Mat width cols)
  expectedRe : Tensor (Mat width neg)
  expectedIm : Tensor (Mat width neg)

def ColumnPlacementTables.args (d : ColumnPlacementTables width neg cols) (ε : ℝ) :
    Tuple Tensor [Flags neg, Flags neg, Flags cols, Mat width cols, Mat width neg, Mat width neg, R0] :=
  .cons d.placeRe (.cons d.placeIm (.cons d.owner (.cons d.columns
    (.cons d.expectedRe (.cons d.expectedIm (.cons (fun _ => ε) .nil))))))

private def counts (place : Tensor (Flags neg)) (k : Coord [cols]) : ℤ :=
  ∑ u : Coord [neg], gate (place u) (k 0).val

theorem columnPlacement_count (node : Nat) (d : ColumnPlacementTables width neg cols)
    (ε : ℝ) (k : Fin cols) :
    ((columnPlacement width neg cols node).eval (d.args ε)).get .here (vecCoord k) =
      2 - ((∑ j : Fin neg, if d.placeRe (vecCoord j) = (k.val : ℤ) then 1 else 0 : ℤ) +
        (∑ j : Fin neg, if d.placeIm (vecCoord j) = (k.val : ℤ) then 1 else 0 : ℤ) : ℤ) := by
  change (∑ u : Coord [cols], ∑ v : Coord [cols],
    (2 - ((counts d.placeRe u + counts d.placeIm v : ℤ) : ℝ)) *
      (gate k.val (u 0).val : ℝ) * (gate k.val (v 0).val : ℝ)) = _
  simp_rw [sumVector]
  change (∑ i : Fin cols, ∑ j : Fin cols,
    (2 - ((counts d.placeRe (vecCoord i) + counts d.placeIm (vecCoord j) : ℤ) : ℝ)) *
      (gate k.val i.val : ℝ) * (gate k.val j.val : ℝ)) = _
  simp only [gate_real_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [counts, sumVector, gate_eq]
  rfl

private theorem ownerEval (place : Tensor (Flags neg)) (owner : Tensor (Flags cols))
    (node : Nat) (j : Fin neg) :
    (∑ u : Coord [neg], ∑ v : Coord [cols],
      (gate (v 0).val (place u) : ℝ) * (gate (owner v) node : ℝ) *
        (gate j.val (u 0).val : ℝ)) =
      ∑ k : Fin cols, if place (vecCoord j) = (k.val : ℤ) ∧ owner (vecCoord k) = node then 1 else 0 := by
  simp_rw [sumVector]
  change (∑ p : Fin neg, ∑ k : Fin cols,
    (gate k.val (place (vecCoord p)) : ℝ) * (gate (owner (vecCoord k)) node : ℝ) *
      (gate j.val p.val : ℝ)) = _
  simp only [gate_real_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : place (vecCoord j) = (k.val : ℤ) <;>
    simp [gate_real, h, eq_comm (a := (k.val : ℤ))]

theorem columnPlacement_ownerRe (node : Nat) (d : ColumnPlacementTables width neg cols)
    (ε : ℝ) (j : Fin neg) :
    ((columnPlacement width neg cols node).eval (d.args ε)).get (.next .here) (vecCoord j) =
      ∑ k : Fin cols, if d.placeRe (vecCoord j) = (k.val : ℤ) ∧ d.owner (vecCoord k) = node then 1 else 0 :=
  ownerEval d.placeRe d.owner node j

theorem columnPlacement_ownerIm (node : Nat) (d : ColumnPlacementTables width neg cols)
    (ε : ℝ) (j : Fin neg) :
    ((columnPlacement width neg cols node).eval (d.args ε)).get (.next (.next .here)) (vecCoord j) =
      ∑ k : Fin cols, if d.placeIm (vecCoord j) = (k.val : ℤ) ∧ d.owner (vecCoord k) = node then 1 else 0 :=
  ownerEval d.placeIm d.owner node j

private def selected (place : Tensor (Flags neg)) (columns : Tensor (Mat width cols))
    (o : Coord [width,neg]) : ℝ :=
  ∑ u : Coord [neg], ∑ v : Coord [width,cols],
    (gate (v 1).val (place u) : ℝ) * columns v * (gate (o 1).val (u 0).val : ℝ) *
      (gate (o 0).val (v 0).val : ℝ)

private theorem selected_eval (place : Tensor (Flags neg)) (columns : Tensor (Mat width cols))
    (i : Fin width) (j : Fin neg) :
    selected place columns (pairCoord i j) =
      ∑ k : Fin cols, if place (vecCoord j) = (k.val : ℤ) then columns (pairCoord i k) else 0 := by
  unfold selected
  simp_rw [sumVector, sumMatrix]
  change (∑ l : Fin neg, ∑ p : Fin width, ∑ k : Fin cols,
    (gate k.val (place (vecCoord l)) : ℝ) * columns (pairCoord p k) * (gate j.val l.val : ℝ) *
      (gate i.val p.val : ℝ)) = _
  simp only [gate_real_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [gate_real, ite_mul, eq_comm (a := place (vecCoord j))]

private theorem equalityEval (place : Tensor (Flags neg)) (columns : Tensor (Mat width cols))
    (expected : Tensor (Mat width neg)) (ε : ℝ) (i : Fin width) (j : Fin neg) :
    (∑ u : Coord [width,neg], ∑ v : Coord [width,neg], ∑ _ : Coord [],
      (ε - Real.sqrt ((selected place columns u - expected v) ^ 2)) *
        (gate i.val (u 0).val : ℝ) * (gate j.val (u 1).val : ℝ) *
        (gate i.val (v 0).val : ℝ) * (gate j.val (v 1).val : ℝ)) =
      ε - |(∑ k : Fin cols, if place (vecCoord j) = (k.val : ℤ) then columns (pairCoord i k) else 0) -
        expected (pairCoord i j)| := by
  simp_rw [sum_scalar, Real.sqrt_sq_eq_abs, sumMatrix]
  change (∑ p : Fin width, ∑ l : Fin neg, ∑ q : Fin width, ∑ m : Fin neg,
    (ε - |selected place columns (pairCoord p l) - expected (pairCoord q m)|) *
      (gate i.val p.val : ℝ) * (gate j.val l.val : ℝ) *
      (gate i.val q.val : ℝ) * (gate j.val m.val : ℝ)) = _
  simp only [gate_real_fin, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [selected_eval]

theorem columnPlacement_eqRe (node : Nat) (d : ColumnPlacementTables width neg cols)
    (ε : ℝ) (i : Fin width) (j : Fin neg) :
    ((columnPlacement width neg cols node).eval (d.args ε)).get
        (.next (.next (.next .here))) (pairCoord i j) =
      ε - |(∑ k : Fin cols, if d.placeRe (vecCoord j) = (k.val : ℤ) then d.columns (pairCoord i k) else 0) -
        d.expectedRe (pairCoord i j)| :=
  equalityEval d.placeRe d.columns d.expectedRe ε i j

theorem columnPlacement_eqIm (node : Nat) (d : ColumnPlacementTables width neg cols)
    (ε : ℝ) (i : Fin width) (j : Fin neg) :
    ((columnPlacement width neg cols node).eval (d.args ε)).get
        (.next (.next (.next (.next .here)))) (pairCoord i j) =
      ε - |(∑ k : Fin cols, if d.placeIm (vecCoord j) = (k.val : ℤ) then d.columns (pairCoord i k) else 0) -
        d.expectedIm (pairCoord i j)| :=
  equalityEval d.placeIm d.columns d.expectedIm ε i j

/-- The placement residuals use the same images at every positive slack. -/
def ColumnPlacementChecks (node : Nat) (d : ColumnPlacementTables width neg cols) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    allPositive [[cols], [neg], [neg], [width,neg], [width,neg]]
      ((columnPlacement width neg cols node).eval (d.args ε))

private theorem placementPositive (out : Tuple Tensor [Vec cols, Vec neg, Vec neg, Mat width neg, Mat width neg]) :
    allPositive [[cols], [neg], [neg], [width,neg], [width,neg]] out ↔
      (∀ u, 0 < out.get .here u) ∧ (∀ u, 0 < out.get (.next .here) u) ∧
      (∀ u, 0 < out.get (.next (.next .here)) u) ∧
      (∀ u, 0 < out.get (.next (.next (.next .here))) u) ∧
      (∀ u, 0 < out.get (.next (.next (.next (.next .here)))) u) := by
  cases out with | cons count out =>
  cases out with | cons ownerRe out =>
  cases out with | cons ownerIm out =>
  cases out with | cons equalRe out =>
  cases out with | cons equalIm out =>
  cases out
  simp [allPositive, Tuple.get]

private theorem exists_owned {place : ℤ} (owner : Fin cols → ℤ) (node : Nat)
    (hp : 0 < ∑ k : Fin cols, if place = (k.val : ℤ) ∧ owner k = node then (1 : ℝ) else 0) :
    ∃ k : Fin cols, place = (k.val : ℤ) ∧ owner k = node := by
  classical
  by_contra! h
  have miss (k : Fin cols) : ¬(place = (k.val : ℤ) ∧ owner k = node) :=
    fun hk => h k hk.1 hk.2
  simp [miss] at hp

private theorem selected_eq (c : Fin cols) (place : ℤ) (a : Fin cols → ℝ)
    (h : place = (c.val : ℤ)) :
    (∑ k : Fin cols, if place = (k.val : ℤ) then a k else 0) = a c := by
  subst place
  simp [Fin.ext_iff.symm]

private theorem eq_of_placement_slack (a b : ℝ) (h : ∀ ε : ℝ, 0 < ε → 0 < ε - |a-b|) :
    a = b := by
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  by_contra hn
  specialize h |a-b| (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hn))
  simp at h

/-- Positive placement residuals give an injection for the two copies together,
with in-range images, the requested owner, and the selected column entries. -/
theorem placement_of_checks (node : Nat) (d : ColumnPlacementTables width neg cols)
    (h : ColumnPlacementChecks node d) :
    ∃ e : Fin neg ⊕ Fin neg → Fin cols, Function.Injective e ∧
      (∀ c, d.owner (vecCoord (e c)) = node) ∧
      (∀ i j, d.columns (pairCoord i (e (.inl j))) = d.expectedRe (pairCoord i j)) ∧
      (∀ i j, d.columns (pairCoord i (e (.inr j))) = d.expectedIm (pairCoord i j)) := by
  classical
  have residuals (ε) (hε : 0 < ε) :=
    (placementPositive ((columnPlacement width neg cols node).eval (d.args ε))).1 (h ε hε)
  have fixed := residuals 1 zero_lt_one
  have ownerRe (j : Fin neg) : ∃ k : Fin cols, d.placeRe (vecCoord j) = (k.val : ℤ) ∧
      d.owner (vecCoord k) = node := by
    have hp := fixed.2.1 (vecCoord j)
    rw [columnPlacement_ownerRe] at hp
    exact exists_owned (fun k => d.owner (vecCoord k)) node hp
  have ownerIm (j : Fin neg) : ∃ k : Fin cols, d.placeIm (vecCoord j) = (k.val : ℤ) ∧
      d.owner (vecCoord k) = node := by
    have hp := fixed.2.2.1 (vecCoord j)
    rw [columnPlacement_ownerIm] at hp
    exact exists_owned (fun k => d.owner (vecCoord k)) node hp
  choose eRe eRe_place eRe_owner using ownerRe
  choose eIm eIm_place eIm_owner using ownerIm
  let e : Fin neg ⊕ Fin neg → Fin cols := Sum.elim eRe eIm
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · have count (k : Fin cols) : (Finset.univ.filter (fun c => e c = k)).card ≤ 1 := by
      have hp := fixed.1 (vecCoord k)
      rw [columnPlacement_count] at hp
      have hsum : (∑ c : Fin neg ⊕ Fin neg, if e c = k then (1 : ℤ) else 0) < 2 := by
        rw [Fintype.sum_sum_type]
        have hz : ((∑ j : Fin neg, if d.placeRe (vecCoord j) = (k.val : ℤ) then 1 else 0 : ℤ) +
            (∑ j : Fin neg, if d.placeIm (vecCoord j) = (k.val : ℤ) then 1 else 0 : ℤ)) < 2 := by
          exact_mod_cast sub_pos.mp hp
        have count_eq (place : Tensor (Flags neg)) (f : Fin neg → Fin cols)
            (encoding : ∀ j, place (vecCoord j) = (f j).val) :
            (∑ j, if f j = k then (1 : ℤ) else 0) =
              ∑ j, if place (vecCoord j) = (k.val : ℤ) then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          have same : place (vecCoord j) = (k.val : ℤ) ↔ f j = k := by
            rw [encoding j, Int.ofNat_inj, Fin.ext_iff]
          by_cases he : f j = k
          · simp only [he, same.mpr he, ite_true]
          · have miss : place (vecCoord j) ≠ (k.val : ℤ) := fun hm => he (same.mp hm)
            simp only [he, miss, ite_false]
        change (∑ j, if eRe j = k then (1 : ℤ) else 0) +
          (∑ j, if eIm j = k then (1 : ℤ) else 0) < 2
        rwa [count_eq d.placeRe eRe eRe_place, count_eq d.placeIm eIm eIm_place]
      have hz : ((Finset.univ.filter (fun c => e c = k)).card : ℤ) < 2 := by
        simpa using hsum
      omega
    intro a b hab
    exact Finset.card_le_one.mp (count (e b)) a (by simp [hab]) b (by simp)
  · intro c
    cases c with
    | inl j => exact eRe_owner j
    | inr j => exact eIm_owner j
  · intro i j
    apply eq_of_placement_slack
    intro ε hε
    have hp := (residuals ε hε).2.2.2.1 (pairCoord i j)
    rw [columnPlacement_eqRe, selected_eq (eRe j) _ _ (eRe_place j)] at hp
    exact hp
  · intro i j
    apply eq_of_placement_slack
    intro ε hε
    have hp := (residuals ε hε).2.2.2.2 (pairCoord i j)
    rw [columnPlacement_eqIm, selected_eq (eIm j) _ _ (eIm_place j)] at hp
    exact hp

end
end AlpogeBuckmaster.Translation.ComplexNode
