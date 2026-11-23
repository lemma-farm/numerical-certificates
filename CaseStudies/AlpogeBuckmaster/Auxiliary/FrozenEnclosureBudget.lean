import Auxiliary.ShiftMesh
import Certificate.FrozenEnclosure
import PaperDefinitions

namespace AlpogeBuckmaster.Translation.FrozenEnclosure
open NumericalCertificates RealNode Breakdown.CertReduction
open ShiftEnclosure (packedEntry readAt readAt_eval mass slice slice_packedEntry)

noncomputable section

/-- The frozen numbers share their witness with the radial heights. -/
def decodeNumbers (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) : ModelFormNumbers :=
  ⟨packedEntry w 0 (strainSlot s), packedEntry w 0 (cubicSlot s)⟩

/-- The budget rows ignore time, point and displacement. -/
def budgetInputs (ε : ℝ) : Tuple Tensor Tests :=
  .cons (fun _ => ε) (.cons (fun _ => 0) (.cons (fun _ => 0) (.cons (fun _ => 0) .nil)))

private def origin : Coord [] := fun i => Fin.elim0 i

def packedMass (s : ShiftEnclosure.Layout) (w : Tensor (Data s)) : ℝ :=
  let env : Tuple Tensor [Data s] := .cons w .nil
  let knots := (slice (.here : Slot [Data s] _) (ShiftEnclosure.offKnot s)).eval env
  let heights := (slice (.here : Slot [Data s] _) (heightOffset s)).eval env
  (mass s.shells 3 (.next .here) .here).eval (.cons heights (.cons knots env)) origin

private def gate (i j : Fin n) : ℝ :=
  ((if (i.val : ℤ) - j.val = 0 then 1 else 0 : ℤ) : ℝ)

private theorem gate_eq (i j : Fin n) : gate i j = if i = j then 1 else 0 := by
  simp [gate, sub_eq_zero, Fin.ext_iff.symm, apply_ite]

/-- Each conclusion uses the corresponding check at all positive slacks. -/
theorem budgetChecks (s : ShiftEnclosure.Layout) (w : Tensor (Data s))
    (pass : ∀ ε : ℝ, 0 < ε →
      allPositive [[], [], [s.shells+2], [], []] ((budget s).eval (.cons w (budgetInputs ε)))) :
    let r := decodeNumbers s w
    let weight := packedEntry w 0 ScalarField.weight.column
    let target := packedEntry w 0 ScalarField.modelFormBound.column
    0 ≤ r.strainLower ∧ 0 ≤ r.gradCubic ∧
    (∀ i ≤ s.shells+1, 0 ≤ packedEntry w (heightOffset s) i) ∧
    packedMass s w ≤ r.gradCubic^3 ∧
    r.strainLower / weight + 2 / Real.sqrt 3 * r.gradCubic / (2 * Real.sqrt weight) ≤ target := by
  let entry (j : ℕ) := (readAt (.here : Slot [Data s] _) j).eval (.cons w .nil)
  have val (j : ℕ) (o : Coord []) : entry j o = packedEntry w 0 j := readAt_eval _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ packedEntry w 0 (strainSlot s)
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have t := (pass ε he).1 origin
    change 0 < ∑ u : Coord [], ∑ _ : Coord [], (entry (strainSlot s) u + ε) at t
    simpa [val, Coord] using t
  · change 0 ≤ packedEntry w 0 (cubicSlot s)
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have t := (pass ε he).2.1 origin
    change 0 < ∑ u : Coord [], ∑ _ : Coord [], (entry (cubicSlot s) u + ε) at t
    simpa [val, Coord] using t
  · intro i hi
    let index : Fin (s.shells+2) := ⟨i, by omega⟩
    let heights : Tensor (Vec (s.shells+2)) :=
      (slice (.here : Slot [Data s] _) (heightOffset s)).eval (.cons w .nil)
    have lookup (j : Fin (s.shells+2)) : heights (vecCoord j) =
        packedEntry w (heightOffset s) j :=
      slice_packedEntry _ _ _ le_rfl j
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have t := (pass ε he).2.2.1 (vecCoord index)
    change 0 < ∑ a : Coord [s.shells+2], ∑ _ : Coord [],
      (heights a + ε) * gate index (a 0) at t
    rw [sumVector] at t
    change 0 < ∑ a : Fin (s.shells+2), ∑ _ : Coord [],
      (heights (vecCoord a) + ε) * gate index a at t
    simpa [gate_eq, mul_ite, lookup, Coord, index] using t
  · change packedMass s w ≤ (packedEntry w 0 (cubicSlot s))^3
    apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have t := (pass ε he).2.2.2.1 origin
    change 0 < ∑ u : Coord [], ∑ _ : Coord [], ∑ _ : Coord [],
      (entry (cubicSlot s) u ^ 3 - packedMass s w + ε) at t
    simpa [val, Coord] using t
  · apply sub_nonneg.mp
    apply (nonnegative_iff_positive_slack _).2
    intro ε he
    have t := (pass ε he).2.2.2.2.1 origin
    change 0 < ∑ a : Coord [], ∑ c : Coord [], ∑ b : Coord [], ∑ t : Coord [], ∑ _ : Coord [],
      (entry ScalarField.modelFormBound.column t -
        (entry (strainSlot s) a / entry ScalarField.weight.column b +
          2 / Real.sqrt 3 * entry (cubicSlot s) c / (2 * Real.sqrt (entry ScalarField.weight.column b))) +
        ε) at t
    simpa [decodeNumbers, val, Coord] using t

end
end AlpogeBuckmaster.Translation.FrozenEnclosure
