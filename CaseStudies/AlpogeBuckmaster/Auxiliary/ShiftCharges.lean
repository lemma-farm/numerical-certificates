import Auxiliary.ShiftScalars

namespace AlpogeBuckmaster.Translation.ShiftEnclosure
open NumericalCertificates
noncomputable section

/-- The two gradient terms use different Hölder exponents. Only the cubic
gradient and the two uniform terms acquire an extra factor 1/2 in the form estimate. -/
def shiftCharge (form : Bool) (weight centreGrad centreSup boxGrad boxSup : ℝ) : ℝ :=
  let divisor := if form then 2 * Real.sqrt weight else Real.sqrt weight
  1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt weight)) * centreGrad + centreSup / divisor +
    (2 / Real.sqrt 3 / divisor * boxGrad + boxSup / divisor)

private theorem chargeMap_mem (form : Bool) : (if form then shiftSum else gapSum) ∈ scalarChecks := by
  apply List.mem_append_left
  apply List.mem_append_right
  cases form <;> repeat first | exact List.Mem.head _ | apply List.Mem.tail

private theorem charge_eval (form : Bool) (w : Tensor ScalarWitness) (ε : ℝ) (o : Coord []) :
    let v := scalarValue w
    ((if form then shiftSum else gapSum).eval (.cons w (.cons (fun _ => ε) .nil))).get .here o =
      v (if form then .formShift else .gapSize) -
        shiftCharge form (v .weight) (v .centreGrad) (v .centreSup) (v .boxGrad) (v .boxSup) + ε := by
  intro v
  let env : Tuple Tensor [ScalarWitness,R0] := .cons w (.cons (fun _ => ε) .nil)
  let entry (f : ScalarField) := (readField (.here : Slot [ScalarWitness,R0] _) f).eval env
  have entry_eq (f u) : entry f u = v f := readField_eval _ _ _ _
  cases form
  · change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [],
      ∑ f : Coord [], ∑ _ : Coord [], (entry .gapSize a - shiftCharge false (entry .weight b)
        (entry .centreGrad c) (entry .centreSup d) (entry .boxGrad e) (entry .boxSup f) + ε)) = _
    simp [entry_eq,Coord]
  · change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [],
      ∑ f : Coord [], ∑ _ : Coord [], (entry .formShift a - shiftCharge true (entry .weight b)
        (entry .centreGrad c) (entry .centreSup d) (entry .boxGrad e) (entry .boxSup f) + ε)) = _
    simp [entry_eq,Coord]

attribute [local irreducible] Region.Mem scalarChecks collectScalars

private theorem scalar_charge (form : Bool) (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    shiftCharge form (v .weight) (v .centreGrad) (v .centreSup) (v .boxGrad) (v .boxSup) ≤
      v (if form then .formShift else .gapSize) := by
  intro v
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε he
  have h := scalar_check w _ (chargeMap_mem form) ε he
  exact (charge_eval form w.val ε _ ▸ h)

theorem shift_charge_bound (s : Layout) (w : (certificate s).witness) (form : Bool) :
    let v := fun (f : ScalarField) => packedEntry w.val 0 f.column
    shiftCharge form (v .weight) (v .centreGrad) (v .centreSup) (v .boxGrad) (v .boxSup) ≤
      v (if form then .formShift else .gapSize) := by
  have eq (f : ScalarField) : scalarValue (scalarWitness s w).val f = packedEntry w.val 0 f.column :=
    scalarData_value s w.val f
  simpa only [eq] using scalar_charge form (scalarWitness s w)

end
end AlpogeBuckmaster.Translation.ShiftEnclosure
