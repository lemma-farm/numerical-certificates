import Auxiliary.ScalarBounds
import Translation.ScalarData

namespace AlpogeBuckmaster.Translation

open NumericalCertificates Breakdown Breakdown.CertCell
noncomputable section

/-- The paper inequalities and constants determined by the scalar table. -/
structure ScalarBounds (s : Inputs) : Prop where
  coerciveL2_ge : Real.sqrt ((1 + s.N.epsSup + s.N.epsGradSup / Real.sqrt s.D.cert.weight) ^ 2 /
    s.D.coercivity + s.N.ratio / (s.D.pieces 0).cμ) / Real.sqrt s.D.coercivity ≤ s.D.cert.coerciveL2
  coercivePin_ge : Real.sqrt (s.D.pinWeight / s.D.coercivity) ≤ s.D.cert.coercivePin
  weight_pos : 0 < s.D.cert.weight
  stiffRadius_nonneg : 0 ≤ s.D.cert.stiffRadius
  weight_le_weightMax : s.D.cert.weight ≤ s.D.cert.weightMax
  multiplierWeight_pos : 0 < s.D.cert.multiplierWeight
  coerciveL2_nonneg : 0 ≤ s.D.cert.coerciveL2
  coercivePin_nonneg : 0 ≤ s.D.cert.coercivePin
  rowBound_nonneg : 0 ≤ s.D.cert.rowBound
  gapSize_nonneg : 0 ≤ s.D.cert.gapSize
  formShift_nonneg : 0 ≤ s.D.cert.formShift
  transfer_lt : s.D.cert.transferLoss < 1
  coerciveTotal_ge : s.D.cert.coerciveL2 + s.D.cert.rowBound ≤ (1 - s.D.cert.transferLoss) * s.D.cert.coerciveTotal
  coerciveTotal_pos : 0 < s.D.cert.coerciveTotal
  actuatorBound_nonneg : 0 ≤ s.D.cert.actuatorBound
  modelFormBound_nonneg : 0 ≤ s.D.cert.modelFormBound
  formBound_ge : s.D.cert.modelFormBound + s.D.cert.formShift ≤ s.D.cert.formBound
  sizeBound_nonneg : 0 ≤ s.D.cert.sizeBound
  supBound_pos : 0 < s.D.cert.supBound
  twist_pos : 0 < s.D.cert.twist
  small_first : 2 * s.D.cert.coerciveTotal * supBoundFactor s.D.cert.weight * s.D.cert.supBound < 1
  small_second : 4 * s.D.cert.sizeBound ^ 2 *
    ((1 / s.D.cert.weight + 2 * (s.D.cert.periodMax / s.D.cert.twist) * s.D.cert.formBound)
      + 2 * (s.D.cert.periodMax / s.D.cert.twist) * (s.D.cert.actuatorBound / s.D.cert.multiplierWeight)
      + 2 * (s.D.cert.periodMax / s.D.cert.twist) / s.D.cert.coerciveTotal) ≤ s.D.cert.supBound ^ 2
  small_third : 4 * (1 / s.D.cert.weight + 2 * (s.D.cert.periodMax / s.D.cert.twist) * s.D.cert.formBound) *
    s.D.cert.sizeBound ^ 2 + 4 * (s.D.cert.periodMax / s.D.cert.twist) * s.D.cert.sizeBound *
      (s.D.cert.defectMax + 2 * supBoundFactor s.D.cert.weight * s.D.cert.sizeBound * s.D.cert.supBound
        + 2 * (s.D.cert.actuatorBound / s.D.cert.multiplierWeight) * s.D.cert.sizeBound) ≤ s.D.cert.supBound ^ 2
  stiffNorm_nonneg : 0 ≤ s.D.cert.stiffNorm
  stiff_inclusion : 2 * s.D.cert.sizeBound * s.D.cert.stiffNorm / s.D.cert.multiplierWeight +
    s.D.cert.stiffOffset ≤ s.D.cert.stiffRadius
  centreSup_nonneg : 0 ≤ s.B.shift.centreSup
  centreGrad_nonneg : 0 ≤ s.B.shift.centreGrad
  boxSup_nonneg : 0 ≤ s.B.shift.boxSup
  boxGrad_nonneg : 0 ≤ s.B.shift.boxGrad
  gap_sum : CertReduction.gapGradCoeff s.D.cert.weight false * s.B.shift.centreGrad
      + s.B.shift.centreSup / Real.sqrt s.D.cert.weight
      + (CertReduction.gapGradCoeff s.D.cert.weight true * s.B.shift.boxGrad
        + s.B.shift.boxSup / Real.sqrt s.D.cert.weight) ≤ s.D.cert.gapSize
  shift_sum : CertReduction.shiftGradCoeff s.D.cert.weight false * s.B.shift.centreGrad
      + s.B.shift.centreSup / (2 * Real.sqrt s.D.cert.weight)
      + (CertReduction.shiftGradCoeff s.D.cert.weight true * s.B.shift.boxGrad
        + s.B.shift.boxSup / (2 * Real.sqrt s.D.cert.weight)) ≤ s.D.cert.formShift
  coercivity_eq : s.D.coercivity = 3 / 50
  pinWeight_eq : s.D.pinWeight = 1000
  rowWeightMax_eq : s.X.rowWeightMax = 400 * (1 + 2 ^ (-18 : ℤ))

theorem scalarValue_encodeScalars (s : Inputs) (f : ScalarField) :
    scalarValue (encodeScalars s) f = f.value s :=
  encodeScalars_at s f (vecCoord f.index) rfl

attribute [local irreducible] scalarChecks collectScalars

/-- A witness whose entries agree with the inputs supplies all the scalar-table
clauses on that same candidate. -/
theorem scalarBounds_of_witness (s : Inputs) (w : scalarCertificate.witness)
    (agrees : ∀ f, scalarValue w.val f = f.value s) : ScalarBounds s := by
  have pos (f) (h : f ∈ positiveFields) : 0 < f.value s :=
    agrees f ▸ positive_of_scalar_witness w f h
  have nonneg (f) (h : f ∈ nonnegativeFields) : 0 ≤ f.value s :=
    agrees f ▸ nonnegative_of_scalar_witness w f h
  have fixed (f) (num den : ℕ) (h : (f, num, den) ∈ fixedFields) : f.value s = (num : ℝ) / den :=
    agrees f ▸ fixed_of_scalar_witness w f num den h
  refine {
    coerciveL2_ge := ?_
    coercivePin_ge := ?_
    weight_pos := pos .weight (by decide)
    stiffRadius_nonneg := nonneg .stiffRadius (by decide)
    weight_le_weightMax := ?_
    multiplierWeight_pos := pos .multiplierWeight (by decide)
    coerciveL2_nonneg := nonneg .coerciveL2 (by decide)
    coercivePin_nonneg := nonneg .coercivePin (by decide)
    rowBound_nonneg := nonneg .rowBound (by decide)
    gapSize_nonneg := nonneg .gapSize (by decide)
    formShift_nonneg := nonneg .formShift (by decide)
    transfer_lt := ?_
    coerciveTotal_ge := ?_
    coerciveTotal_pos := pos .coerciveTotal (by decide)
    actuatorBound_nonneg := nonneg .actuatorBound (by decide)
    modelFormBound_nonneg := nonneg .modelFormBound (by decide)
    formBound_ge := ?_
    sizeBound_nonneg := nonneg .sizeBound (by decide)
    supBound_pos := pos .supBound (by decide)
    twist_pos := ?_
    small_first := ?_
    small_second := ?_
    small_third := ?_
    stiffNorm_nonneg := nonneg .stiffNorm (by decide)
    stiff_inclusion := ?_
    centreSup_nonneg := nonneg .centreSup (by decide)
    centreGrad_nonneg := nonneg .centreGrad (by decide)
    boxSup_nonneg := nonneg .boxSup (by decide)
    boxGrad_nonneg := nonneg .boxGrad (by decide)
    gap_sum := ?_
    shift_sum := ?_
    coercivity_eq := fixed .coercivity 3 50 (by decide)
    pinWeight_eq := ?_
    rowWeightMax_eq := ?_ }
  · simpa only [agrees, ScalarField.value] using coerciveL2_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using coercivePin_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using weightLe_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using! transferLt_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using! totalGe_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using formGe_of_scalar_witness w
  · have h : 0 < (s.D.cert.twist : ℝ) := pos .twist (by decide)
    exact_mod_cast h
  · simpa only [agrees, ScalarField.value] using! smallFirst_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using smallSecond_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using! smallThird_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using stiffInclusion_of_scalar_witness w
  · simpa only [agrees, ScalarField.value] using! ShiftEnclosure.scalar_charge false w
  · simpa only [agrees, ScalarField.value] using! ShiftEnclosure.scalar_charge true w
  · simpa only [ScalarField.value, Nat.cast_ofNat, Nat.cast_one, div_one] using fixed .pinWeight 1000 1 (by decide)
  · have h : s.X.rowWeightMax = (↑(400 * (2 ^ 18 + 1) : ℕ) : ℝ) / ↑(2 ^ 18 : ℕ) :=
      fixed .rowWeightMax (400 * (2 ^ 18 + 1)) (2 ^ 18) (by decide)
    norm_num at h ⊢
    exact h

end
end AlpogeBuckmaster.Translation
