import Auxiliary.ScalarBounds
import Translation.ScalarData

namespace AlpogeBuckmaster.Translation

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CellLayerSystem
noncomputable section

/-- The paper inequalities and constants determined by the scalar table. -/
structure ScalarBoundsOn (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) : Prop where
  coerciveL2_ge : Real.sqrt ((1 + N.epsSup + N.epsGradSup / Real.sqrt D.cert.weight) ^ 2 /
    D.coercivity + N.ratio / (D.pieces 0).cμ) / Real.sqrt D.coercivity ≤ D.cert.coerciveL2
  coercivePin_ge : Real.sqrt (D.pinWeight / D.coercivity) ≤ D.cert.coercivePin
  weight_pos : 0 < D.cert.weight
  stiffRadius_nonneg : 0 ≤ D.cert.stiffRadius
  weight_le_weightMax : D.cert.weight ≤ D.cert.weightMax
  multiplierWeight_pos : 0 < D.cert.multiplierWeight
  coerciveL2_nonneg : 0 ≤ D.cert.coerciveL2
  coercivePin_nonneg : 0 ≤ D.cert.coercivePin
  rowBound_nonneg : 0 ≤ D.cert.rowBound
  gapSize_nonneg : 0 ≤ D.cert.gapSize
  formShift_nonneg : 0 ≤ D.cert.formShift
  transfer_lt : D.cert.transferLoss < 1
  coerciveTotal_ge : D.cert.coerciveL2 + D.cert.rowBound ≤ (1 - D.cert.transferLoss) * D.cert.coerciveTotal
  coerciveTotal_pos : 0 < D.cert.coerciveTotal
  actuatorBound_nonneg : 0 ≤ D.cert.actuatorBound
  modelFormBound_nonneg : 0 ≤ D.cert.modelFormBound
  formBound_ge : D.cert.modelFormBound + D.cert.formShift ≤ D.cert.formBound
  sizeBound_nonneg : 0 ≤ D.cert.sizeBound
  supBound_pos : 0 < D.cert.supBound
  twist_pos : 0 < D.cert.twist
  small_first : 2 * D.cert.coerciveTotal * supBoundFactor D.cert.weight * D.cert.supBound < 1
  small_second : 4 * D.cert.sizeBound ^ 2 *
    ((1 / D.cert.weight + 2 * (D.cert.periodMax / D.cert.twist) * D.cert.formBound)
      + 2 * (D.cert.periodMax / D.cert.twist) * (D.cert.actuatorBound / D.cert.multiplierWeight)
      + 2 * (D.cert.periodMax / D.cert.twist) / D.cert.coerciveTotal) ≤ D.cert.supBound ^ 2
  small_third : 4 * (1 / D.cert.weight + 2 * (D.cert.periodMax / D.cert.twist) * D.cert.formBound) *
    D.cert.sizeBound ^ 2 + 4 * (D.cert.periodMax / D.cert.twist) * D.cert.sizeBound *
      (D.cert.defectMax + 2 * supBoundFactor D.cert.weight * D.cert.sizeBound * D.cert.supBound
        + 2 * (D.cert.actuatorBound / D.cert.multiplierWeight) * D.cert.sizeBound) ≤ D.cert.supBound ^ 2
  stiffNorm_nonneg : 0 ≤ D.cert.stiffNorm
  stiff_inclusion : 2 * D.cert.sizeBound * D.cert.stiffNorm / D.cert.multiplierWeight +
    D.cert.stiffOffset ≤ D.cert.stiffRadius
  centreSup_nonneg : 0 ≤ B.shift.centreSup
  centreGrad_nonneg : 0 ≤ B.shift.centreGrad
  boxSup_nonneg : 0 ≤ B.shift.boxSup
  boxGrad_nonneg : 0 ≤ B.shift.boxGrad
  gap_sum : CertReduction.gapGradCoeff D.cert.weight false * B.shift.centreGrad
      + B.shift.centreSup / Real.sqrt D.cert.weight
      + (CertReduction.gapGradCoeff D.cert.weight true * B.shift.boxGrad
        + B.shift.boxSup / Real.sqrt D.cert.weight) ≤ D.cert.gapSize
  shift_sum : CertReduction.shiftGradCoeff D.cert.weight false * B.shift.centreGrad
      + B.shift.centreSup / (2 * Real.sqrt D.cert.weight)
      + (CertReduction.shiftGradCoeff D.cert.weight true * B.shift.boxGrad
        + B.shift.boxSup / (2 * Real.sqrt D.cert.weight)) ≤ D.cert.formShift
  coercivity_eq : D.coercivity = 3 / 50
  pinWeight_eq : D.pinWeight = 1000
  rowWeightMax_eq : X.rowWeightMax = 400 * (1 + 2 ^ (-18 : ℤ))

abbrev ScalarBounds (s : Inputs) : Prop := ScalarBoundsOn s.D s.X s.N s.B

namespace ScalarBounds
export ScalarBoundsOn (mk
  coerciveL2_ge coercivePin_ge weight_pos stiffRadius_nonneg weight_le_weightMax multiplierWeight_pos
  coerciveL2_nonneg coercivePin_nonneg rowBound_nonneg gapSize_nonneg formShift_nonneg transfer_lt
  coerciveTotal_ge coerciveTotal_pos actuatorBound_nonneg modelFormBound_nonneg formBound_ge sizeBound_nonneg
  supBound_pos twist_pos small_first small_second small_third stiffNorm_nonneg
  stiff_inclusion centreSup_nonneg centreGrad_nonneg boxSup_nonneg boxGrad_nonneg gap_sum
  shift_sum coercivity_eq pinWeight_eq rowWeightMax_eq)
end ScalarBounds

theorem scalarValue_encodeScalars (s : Inputs) (f : ScalarField) :
    scalarValue (encodeScalars s) f = f.value s :=
  encodeScalars_at s f (vecCoord f.index) rfl

attribute [local irreducible] scalarChecks collectScalars

/-- A witness whose entries agree with the inputs supplies all the scalar-table
clauses on that same candidate. -/
theorem scalarBoundsOn_of_witness (D : CellLayerData k C nE nM) (X : Instance.InstanceData k C nE nM)
    (N : CoerciveNumbers) (B : ReductionEntries k) (w : scalarCertificate.witness)
    (agrees : ∀ f, scalarValue w.val f = f.valueOf D X N B) : ScalarBoundsOn D X N B := by
  have pos (f) (h : f ∈ positiveFields) : 0 < f.valueOf D X N B :=
    agrees f ▸ positive_of_scalar_witness w f h
  have nonneg (f) (h : f ∈ nonnegativeFields) : 0 ≤ f.valueOf D X N B :=
    agrees f ▸ nonnegative_of_scalar_witness w f h
  have fixed (f) (num den : ℕ) (h : (f, num, den) ∈ fixedFields) : f.valueOf D X N B = (num : ℝ) / den :=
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
  · simpa only [agrees, ScalarField.valueOf] using coerciveL2_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using coercivePin_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using weightLe_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using! transferLt_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using! totalGe_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using formGe_of_scalar_witness w
  · have h : 0 < (D.cert.twist : ℝ) := pos .twist (by decide)
    exact_mod_cast h
  · simpa only [agrees, ScalarField.valueOf] using! smallFirst_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using smallSecond_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using! smallThird_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using stiffInclusion_of_scalar_witness w
  · simpa only [agrees, ScalarField.valueOf] using! ShiftEnclosure.scalar_charge false w
  · simpa only [agrees, ScalarField.valueOf] using! ShiftEnclosure.scalar_charge true w
  · simpa only [ScalarField.valueOf, Nat.cast_ofNat, Nat.cast_one, div_one] using fixed .pinWeight 1000 1 (by decide)
  · have h : X.rowWeightMax = (↑(400 * (2 ^ 18 + 1) : ℕ) : ℝ) / ↑(2 ^ 18 : ℕ) :=
      fixed .rowWeightMax (400 * (2 ^ 18 + 1)) (2 ^ 18) (by decide)
    norm_num at h ⊢
    exact h

theorem scalarBounds_of_witness (s : Inputs) (w : scalarCertificate.witness)
    (agrees : ∀ f, scalarValue w.val f = f.value s) : ScalarBounds s :=
  scalarBoundsOn_of_witness s.D s.X s.N s.B w agrees

end
end AlpogeBuckmaster.Translation
