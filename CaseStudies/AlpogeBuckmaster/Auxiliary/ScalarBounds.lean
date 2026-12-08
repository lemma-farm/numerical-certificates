import Auxiliary.ScalarFields

namespace AlpogeBuckmaster.Translation
open NumericalCertificates
noncomputable section

attribute [local irreducible] Region.Mem scalarChecks collectScalars

private def scalarArgs (p : Tensor ScalarWitness) (ε : ℝ) : Tuple Tensor [ScalarWitness, R0] :=
  .cons p (.cons (fun _ => ε) .nil)

private def scalarEntry (p : Tensor ScalarWitness) (ε : ℝ) (f : ScalarField) : Tensor R0 :=
  (readField .here f).eval (scalarArgs p ε)

private theorem scalarEntry_eval (p : Tensor ScalarWitness) (ε : ℝ) (f : ScalarField)
    (u : Coord []) : scalarEntry p ε f u = scalarValue p f :=
  readField_eval _ _ _ _

private theorem weakScalarCheck (w : scalarCertificate.witness)
    (m : TensorMap [ScalarWitness, R0] [R0]) (hm : m ∈ scalarChecks) (a b : ℝ)
    (eval : ∀ ε (o : Coord []), (m.eval (scalarArgs w.val ε)).get .here o = b - a + ε) :
    a ≤ b := by
  apply sub_nonneg.mp
  apply (nonnegative_iff_positive_slack _).2
  intro ε hε
  exact eval ε _ ▸ scalar_check w m hm ε hε

private theorem strictScalarCheck (w : scalarCertificate.witness)
    (m : TensorMap [ScalarWitness, R0] [R0]) (hm : m ∈ scalarChecks) (a : ℝ)
    (eval : ∀ o : Coord [], (m.eval (scalarArgs w.val 1)).get .here o = 1 - a) :
    a < 1 :=
  sub_pos.mp (eval _ ▸ scalar_check w m hm 1 zero_lt_one)

local macro "scalar_check_mem" : tactic =>
  `(tactic| (
    unfold scalarChecks
    apply List.mem_append_left
    apply List.mem_append_right
    simp only [List.mem_cons, true_or, or_true]))

theorem weightLe_of_scalar_witness (w : scalarCertificate.witness) :
    scalarValue w.val .weight ≤ scalarValue w.val .weightMax := by
  apply weakScalarCheck w weightLe (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ _ : Coord [], (x .weightMax b - x .weight a + ε)) = _
  simp [x, scalarEntry_eval, Coord]

theorem transferLt_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    (v .coerciveL2 + v .rowBound) * v .gapSize < 1 := by
  intro v
  apply strictScalarCheck w transferLt (by scalar_check_mem)
  intro o
  let x := scalarEntry w.val 1
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [],
    (1 - (x .coerciveL2 a + x .rowBound b) * x .gapSize c)) = _
  simp [x, v, scalarEntry_eval, Coord]

theorem totalGe_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    v .coerciveL2 + v .rowBound ≤ (1 - (v .coerciveL2 + v .rowBound) * v .gapSize) * v .coerciveTotal := by
  intro v
  apply weakScalarCheck w totalGe (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ _ : Coord [],
    ((1 - (x .coerciveL2 a + x .rowBound b) * x .gapSize c) * x .coerciveTotal d -
      (x .coerciveL2 a + x .rowBound b) + ε)) = _
  simp [x, v, scalarEntry_eval, Coord]

theorem formGe_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    v .modelFormBound + v .formShift ≤ v .formBound := by
  intro v
  apply weakScalarCheck w formGe (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ _ : Coord [],
    (x .formBound c - (x .modelFormBound a + x .formShift b) + ε)) = _
  simp [x, v, scalarEntry_eval, Coord]

theorem stiffInclusion_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    2 * v .sizeBound * v .stiffNorm / v .multiplierWeight + v .stiffOffset ≤ v .stiffRadius := by
  intro v
  apply weakScalarCheck w stiffInclusion (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [], ∑ _ : Coord [],
    (x .stiffRadius e - (2 * x .sizeBound a * x .stiffNorm b / x .multiplierWeight c + x .stiffOffset d) + ε)) = _
  simp [x, v, scalarEntry_eval, Coord]

private def scalarSupFactor (weight : ℝ) : ℝ :=
  1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt weight))

theorem smallFirst_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    2 * v .coerciveTotal * (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (v .weight)))) * v .supBound < 1 := by
  intro v
  apply strictScalarCheck w smallFirst (by scalar_check_mem)
  intro o
  let x := scalarEntry w.val 1
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [],
    (1 - 2 * x .coerciveTotal a * scalarSupFactor (x .weight b) * x .supBound c)) = _
  simp [x, v, scalarEntry_eval, scalarSupFactor, Coord]

theorem smallSecond_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    4 * v .sizeBound ^ 2 * ((1 / v .weight + 2 * (v .periodMax / v .twist) * v .formBound)
      + 2 * (v .periodMax / v .twist) * (v .actuatorBound / v .multiplierWeight)
      + 2 * (v .periodMax / v .twist) / v .coerciveTotal) ≤ v .supBound ^ 2 := by
  intro v
  apply weakScalarCheck w smallSecond (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [],
    ∑ f : Coord [], ∑ g : Coord [], ∑ h : Coord [], ∑ i : Coord [], ∑ _ : Coord [],
    (x .supBound i ^ 2 - 4 * x .sizeBound a ^ 2 *
      ((1 / x .weight b + 2 * (x .periodMax c / x .twist d) * x .formBound e)
        + 2 * (x .periodMax c / x .twist d) * (x .actuatorBound f / x .multiplierWeight g)
        + 2 * (x .periodMax c / x .twist d) / x .coerciveTotal h) + ε)) = _
  simp [x, v, scalarEntry_eval, Coord]

theorem smallThird_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    4 * (1 / v .weight + 2 * (v .periodMax / v .twist) * v .formBound) * v .sizeBound ^ 2
      + 4 * (v .periodMax / v .twist) * v .sizeBound * (v .defectMax
        + 2 * (1 / Real.sqrt (2 * Real.pi * (2 * Real.sqrt (v .weight)))) * v .sizeBound * v .supBound
        + 2 * (v .actuatorBound / v .multiplierWeight) * v .sizeBound) ≤ v .supBound ^ 2 := by
  intro v
  apply weakScalarCheck w smallThird (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [],
    ∑ f : Coord [], ∑ g : Coord [], ∑ h : Coord [], ∑ i : Coord [], ∑ _ : Coord [],
    (x .supBound i ^ 2 -
      (4 * (1 / x .weight b + 2 * (x .periodMax c / x .twist d) * x .formBound e) * x .sizeBound a ^ 2
        + 4 * (x .periodMax c / x .twist d) * x .sizeBound a * (x .defectMax h
          + 2 * scalarSupFactor (x .weight b) * x .sizeBound a * x .supBound i
          + 2 * (x .actuatorBound f / x .multiplierWeight g) * x .sizeBound a)) + ε)) = _
  simp [x, v, scalarEntry_eval, scalarSupFactor, Coord]

theorem coerciveL2_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    Real.sqrt ((1 + v .epsSup + v .epsGradSup / Real.sqrt (v .weight)) ^ 2 / v .coercivity
      + v .ratio / v .cMu) / Real.sqrt (v .coercivity) ≤ v .coerciveL2 := by
  intro v
  apply weakScalarCheck w coerciveL2Ge (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [],
    ∑ e : Coord [], ∑ f : Coord [], ∑ g : Coord [], ∑ _ : Coord [],
    (x .coerciveL2 a - Real.sqrt ((1 + x .epsSup b + x .epsGradSup c / Real.sqrt (x .weight d)) ^ 2
      / x .coercivity e + x .ratio f / x .cMu g) / Real.sqrt (x .coercivity e) + ε)) = _
  simp [x, v, scalarEntry_eval, Coord]

theorem coercivePin_of_scalar_witness (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    Real.sqrt (v .pinWeight / v .coercivity) ≤ v .coercivePin := by
  intro v
  apply weakScalarCheck w coercivePinGe (by scalar_check_mem)
  intro ε o
  let x := scalarEntry w.val ε
  change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ _ : Coord [],
    (x .coercivePin a - Real.sqrt (x .pinWeight b / x .coercivity c) + ε)) = _
  simp [x, v, scalarEntry_eval, Coord]

namespace ShiftEnclosure

/-- The two gradient terms use different Hölder exponents. Only the cubic
gradient and the two uniform terms acquire an extra factor 1/2 in the form estimate. -/
def shiftCharge (form : Bool) (weight centreGrad centreSup boxGrad boxSup : ℝ) : ℝ :=
  let divisor := if form then 2 * Real.sqrt weight else Real.sqrt weight
  scalarSupFactor weight * centreGrad + centreSup / divisor +
    (2 / Real.sqrt 3 / divisor * boxGrad + boxSup / divisor)

theorem scalar_charge (form : Bool) (w : scalarCertificate.witness) :
    let v := scalarValue w.val
    shiftCharge form (v .weight) (v .centreGrad) (v .centreSup) (v .boxGrad) (v .boxSup) ≤
      v (if form then .formShift else .gapSize) := by
  intro v
  have hm : (if form then shiftSum else gapSum) ∈ scalarChecks := by
    cases form
    · change gapSum ∈ scalarChecks
      scalar_check_mem
    · change shiftSum ∈ scalarChecks
      scalar_check_mem
  apply weakScalarCheck w _ hm
  intro ε o
  let x := scalarEntry w.val ε
  cases form
  · change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [],
      ∑ f : Coord [], ∑ _ : Coord [], (x .gapSize a - shiftCharge false (x .weight b)
        (x .centreGrad c) (x .centreSup d) (x .boxGrad e) (x .boxSup f) + ε)) = _
    simp [x, v, scalarEntry_eval, Coord]
  · change (∑ a : Coord [], ∑ b : Coord [], ∑ c : Coord [], ∑ d : Coord [], ∑ e : Coord [],
      ∑ f : Coord [], ∑ _ : Coord [], (x .formShift a - shiftCharge true (x .weight b)
        (x .centreGrad c) (x .centreSup d) (x .boxGrad e) (x .boxSup f) + ε)) = _
    simp [x, v, scalarEntry_eval, Coord]

end ShiftEnclosure
end
end AlpogeBuckmaster.Translation
