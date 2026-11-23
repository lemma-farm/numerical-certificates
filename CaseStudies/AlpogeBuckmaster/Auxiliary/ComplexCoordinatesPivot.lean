import Auxiliary.ComplexCoordinates

namespace AlpogeBuckmaster.Translation.ComplexNode
open NumericalCertificates RealNode CoordinateEvaluation
noncomputable section

/-- Arguments of the pivot residuals in the order used by `pivotTransport`. -/
def pivotArgs (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor ε : ℝ) :
    Tuple Tensor [Flags n, Flags n, Vec n, Flags n, Vec n, Vec n, Flags width, Vec width, R0, R0] :=
  .cons re (.cons im (.cons sgn (.cons pivot (.cons value (.cons radius
    (.cons treePivot (.cons slack (.cons (fun _ => factor) (.cons (fun _ => ε) .nil)))))))))

private def ownsFlag (p r i k : ℤ) : ℤ :=
  (1 - delta p) * (1 - (1 - delta (r - k)) * (1 - delta (i - k)))

private theorem ownsFlag_eq (p r i k : ℤ) :
    ownsFlag p r i k = if p ≠ 0 ∧ (r = k ∨ i = k) then 1 else 0 := by
  by_cases hp : p = 0 <;> by_cases hr : r = k <;> by_cases hi : i = k <;>
    simp [ownsFlag, delta, sub_eq_zero, hp, hr, hi]

private def ownerFlag (pivot re im : Tensor (Flags n)) (j : Fin n) (k : Fin width) : ℤ :=
  ownsFlag (pivot (vecCoord j)) (re (vecCoord j)) (im (vecCoord j)) k.val

private def ownerTable (pivot re im : Tensor (Flags n)) : Tensor ⟨.int,[n,width]⟩ :=
  fun u => ∑ p : Coord [n], ∑ r : Coord [n], ∑ i : Coord [n],
    ownsFlag (pivot p) (re r) (im i) (colAxis u).val * gate (rowAxis u) (axis p) *
      gate (rowAxis u) (axis r) * gate (rowAxis u) (axis i)

private theorem ownerTable_eval (pivot re im : Tensor (Flags n)) (j : Fin n) (k : Fin width) :
    ownerTable pivot re im (pairCoord j k) = ownerFlag pivot re im j k := by
  unfold ownerTable
  change (∑ p : Coord [n], ∑ r : Coord [n], ∑ i : Coord [n],
    ownsFlag (pivot p) (re r) (im i) k.val * (gate j (axis p) : ℤ) *
      (gate j (axis r) : ℤ) * (gate j (axis i) : ℤ)) = _
  have reduce (f : Coord [n] → ℤ) (i : Fin n) :
      (∑ u, f u * gate i (axis u)) = f (vecCoord i) := sum_gate_vec f i
  simp_rw [reduce]
  rfl

private def ownerCount (pivot re im : Tensor (Flags n)) (k : Fin width) : ℤ :=
  ∑ j : Fin n, ownerFlag pivot re im j k

private def countTable (pivot re im : Tensor (Flags n)) : Tensor (Flags width) :=
  fun u => ∑ a : Coord [n,width], ownerTable pivot re im a * gate (axis u) (colAxis a)

private theorem countTable_eval (pivot re im : Tensor (Flags n)) (k : Fin width) :
    countTable pivot re im (vecCoord k) = ownerCount pivot re im k := by
  unfold countTable ownerCount
  rw [sumMatrix]
  change (∑ j : Fin n, ∑ l : Fin width, ownerTable pivot re im (pairCoord j l) * gate k l) = _
  simp [gate_eq, mul_ite, ownerTable_eval]

-- Unfold the DSL's slot construction before evaluating the selected tensor.
open Lean Elab Tactic in
local elab "pivot_steps" : tactic => do
  let dslPrefix := Name.num `_private.NumericalCertificates.DSL 0
  let mkDslId n := mkCIdent (dslPrefix ++ `NumericalCertificates ++ n)
  let inputs := mkDslId `withInputs
  let refs := mkDslId `inputRefs
  let lift := mkDslId `liftRefs
  let bound := mkDslId `withBound
  evalTactic (← `(tactic| simp only [pivotTransport, pivotArgs, $inputs:ident, $refs:ident,
    $lift:ident, $bound:ident, TensorMap.eval, Tuple.get, selectTensors]))

theorem pivotTransport_signEq (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor ε : ℝ) (j : Fin n) :
    ((pivotTransport n width).eval (pivotArgs re im sgn pivot value radius treePivot slack factor ε)).get
      .here (vecCoord j) = ε - (if pivot (vecCoord j) ≠ 0 then |sgn (vecCoord j) ^ 2 - 1| else 0) := by
  pivot_steps
  change (∑ p : Coord [n], ∑ s : Coord [n], ∑ _ : Coord [],
    (ε - (1 - (delta (pivot p) : ℝ)) * Real.sqrt ((sgn s ^ 2 - 1) ^ 2)) *
      (gate j (axis p) : ℝ) * (gate j (axis s) : ℝ)) = _
  simp_rw [sum_scalar]
  simp_rw [sum_gate_vec, Real.sqrt_sq_eq_abs]
  by_cases h : pivot (vecCoord j) = 0 <;> simp [delta, h]

theorem pivotTransport_distinct (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor ε : ℝ) (j : Fin n) :
    ((pivotTransport n width).eval (pivotArgs re im sgn pivot value radius treePivot slack factor ε)).get
      (.next .here) (vecCoord j) =
      if pivot (vecCoord j) ≠ 0 ∧ re (vecCoord j) ≠ -1 ∧ re (vecCoord j) = im (vecCoord j)
      then 0 else 1 := by
  pivot_steps
  change (∑ p : Coord [n], ∑ r : Coord [n], ∑ i : Coord [n],
    (1 - (1 - (delta (pivot p) : ℝ)) * (1 - (delta (re r - (-1)) : ℝ)) *
      (delta (re r - im i) : ℝ)) * (gate j (axis p) : ℝ) * (gate j (axis r) : ℝ) * (gate j (axis i) : ℝ)) = _
  simp_rw [sum_gate_vec]
  simp only [delta, sub_eq_zero]
  by_cases hp : pivot (vecCoord j) = 0 <;> by_cases hr : re (vecCoord j) = -1 <;>
    simp only [hp, hr, ite_true, ite_false]
  all_goals split <;> simp_all

theorem pivotTransport_imageEq (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor ε : ℝ) (k : Fin width) :
    ((pivotTransport n width).eval (pivotArgs re im sgn pivot value radius treePivot slack factor ε)).get
      (.next (.next .here)) (vecCoord k) =
      if ((∃ j : Fin n, pivot (vecCoord j) ≠ 0 ∧
          (re (vecCoord j) = (k.val : ℤ) ∨ im (vecCoord j) = (k.val : ℤ))) ↔
        treePivot (vecCoord k) ≠ 0) then 1 else 0 := by
  pivot_steps
  change (∑ c : Coord [width], ∑ p : Coord [width],
    (delta (delta (countTable pivot re im c) - delta (treePivot p)) : ℝ) *
      (gate k (axis c) : ℝ) * (gate k (axis p) : ℝ)) = _
  simp_rw [sum_gate_vec, countTable_eval]
  have owns (j : Fin n) := ownsFlag_eq (pivot (vecCoord j)) (re (vecCoord j))
    (im (vecCoord j)) (k.val : ℤ)
  have nonzero : ownerCount pivot re im k ≠ 0 ↔
      ∃ j : Fin n, pivot (vecCoord j) ≠ 0 ∧
        (re (vecCoord j) = (k.val : ℤ) ∨ im (vecCoord j) = (k.val : ℤ)) := by
    classical
    rw [ownerCount]
    simp only [ownerFlag, owns]
    constructor
    · intro h
      by_contra missing
      apply h
      apply Finset.sum_eq_zero
      intro j _
      exact ite_eq_right (fun hj => missing ⟨j, hj⟩)
    · rintro ⟨j, hj⟩
      have h := Finset.single_le_sum
        (f := fun l : Fin n => if pivot (vecCoord l) ≠ 0 ∧
          (re (vecCoord l) = (k.val : ℤ) ∨ im (vecCoord l) = (k.val : ℤ)) then (1 : ℤ) else 0)
        (fun l _ => by split <;> omega) (Finset.mem_univ j)
      rw [ite_eq_left hj] at h
      omega
  simp only [← nonzero]
  by_cases h : ownerCount pivot re im k = 0 <;>
    by_cases hp : treePivot (vecCoord k) = 0 <;> simp [delta, h, hp]

private def slackTable (pivot re im : Tensor (Flags n)) (value radius : Tensor (Vec n)) :
    Tensor (Vec width) :=
  fun k => ∑ a : Coord [n,width], ∑ v : Coord [n], ∑ r : Coord [n],
    (ownerTable pivot re im a : ℝ) * (value v - radius r) * (gate (axis k) (colAxis a) : ℝ) *
      (gate (rowAxis a) (axis v) : ℝ) * (gate (rowAxis a) (axis r) : ℝ)

private theorem slackTable_eval (pivot re im : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (k : Fin width) : slackTable pivot re im value radius (vecCoord k) =
    ∑ j : Fin n, if pivot (vecCoord j) ≠ 0 ∧
        (re (vecCoord j) = (k.val : ℤ) ∨ im (vecCoord j) = (k.val : ℤ))
      then value (vecCoord j) - radius (vecCoord j) else 0 := by
  unfold slackTable
  simp_rw [sum_gate_vec]
  rw [sumMatrix]
  change (∑ j : Fin n, ∑ l : Fin width,
    (ownerTable pivot re im (pairCoord j l) : ℝ) * (value (vecCoord j) - radius (vecCoord j)) *
      (gate k l : ℝ)) = _
  simp_rw [sum_gate, ownerTable_eval, ownerFlag, ownsFlag_eq]
  apply Finset.sum_congr rfl
  intro j _
  split <;> simp

theorem pivotTransport_slackLe (re im : Tensor (Flags n)) (sgn : Tensor (Vec n))
    (pivot : Tensor (Flags n)) (value radius : Tensor (Vec n))
    (treePivot : Tensor (Flags width)) (slack : Tensor (Vec width)) (factor ε : ℝ) (k : Fin width) :
    ((pivotTransport n width).eval (pivotArgs re im sgn pivot value radius treePivot slack factor ε)).get
      (.next (.next (.next .here))) (vecCoord k) =
      ε + (if treePivot (vecCoord k) ≠ 0 then factor * (∑ j : Fin n,
        if pivot (vecCoord j) ≠ 0 ∧ (re (vecCoord j) = (k.val : ℤ) ∨ im (vecCoord j) = (k.val : ℤ))
        then value (vecCoord j) - radius (vecCoord j) else 0) - slack (vecCoord k) else 0) := by
  pivot_steps
  change (∑ p : Coord [width], ∑ v : Coord [width], ∑ _ : Coord [], ∑ s : Coord [width], ∑ _ : Coord [],
    (ε + (1 - (delta (treePivot p) : ℝ)) * (factor * slackTable pivot re im value radius v - slack s)) *
      (gate k (axis p) : ℝ) * (gate k (axis v) : ℝ) * (gate k (axis s) : ℝ)) = _
  simp_rw [sum_scalar]
  simp_rw [sum_gate_vec, slackTable_eval]
  by_cases h : treePivot (vecCoord k) = 0 <;> simp [delta, h]

end
end AlpogeBuckmaster.Translation.ComplexNode
