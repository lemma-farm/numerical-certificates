import Auxiliary.CertificateScalarsTwist
import Translation.ScalarBounds

namespace AlpogeBuckmaster.Translation.CertificateScalars

open NumericalCertificates Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem
open RowActuators (Layout)
open ShapeCandidate (Data Tests)
noncomputable section

/-- Install the scalar columns that are left to the ambient candidate by the shape decoder. -/
def withScalars (v : ScalarField → ℝ) (d : ExtendedCertificateData k) : ExtendedCertificateData k :=
  {d with
    weightMax := v .weightMax
    multiplierWeight := v .multiplierWeight
    coerciveTotal := v .coerciveTotal
    actuatorBound := v .actuatorBound
    modelFormBound := v .modelFormBound
    formBound := v .formBound
    sizeBound := v .sizeBound
    supBound := v .supBound
    twist := decodeTwist (v .twist)
    periodMax := v .periodMax
    defectMax := v .defectMax
    stiffOffset := v .stiffOffset }

/-- Pass the installed scalar values through the existing cell and shape decoder. -/
def ambientData (s : Layout n) (w : Tensor (Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) :
    CellLayerData s.rowShift.shift.chart.parameters C nE nM :=
  {D with cert := withScalars (value s w) D.cert}

def decodedData (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    CellLayerData s.rowShift.shift.chart.parameters C nE nM :=
  ShapeCandidate.decodedData s w reps (ambientData s w D) count F

/-- The scalar overlay commutes with the cell and shape decoder. -/
theorem decodedData_eq (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    decodedData s w reps D count F = ambientData s w (ShapeCandidate.decodedData s w reps D count F) := rfl

/-- The profile decoder installs its target from the same decoded field and pin. -/
theorem decodedTargetGap_eq_zero (s : Layout n) (w : Tensor (Data s)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) (q : Fin s.rowShift.shift.chart.parameters → ℝ) :
    (decodedData s w reps D count F).cert.targetGap q = 0 := by
  funext i
  exact sub_self _

def decodedInstance (s : Layout n) (w : Tensor (Data s))
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) :
    Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM :=
  {X with rowWeightMax := value s w .rowWeightMax}

def decodedNumbers (s : Layout n) (w : Tensor (Data s)) (N : CoerciveNumbers) : CoerciveNumbers :=
  ShiftEnclosure.withCoercivityNumbers s.rowShift.shift (shiftTable s w) N

def decodedReduction (s : Layout n) (w : Tensor (Data s)) (B : ReductionEntries s.rowShift.shift.chart.parameters) :
    ReductionEntries s.rowShift.shift.chart.parameters :=
  {B with shift := ShiftEnclosure.decodeShift s.rowShift.shift (shiftTable s w)}

def shapeWitness (s : Layout n) (w : (certificate s).witness) : (ShapeCandidate.certificate s).witness :=
  CellConstants.shapeWitness s (cellWitness s w)

def shiftWitness (s : Layout n) (w : (certificate s).witness) : (ShiftEnclosure.certificate s.rowShift.shift).witness :=
  RowShift.shiftWitness s.rowShift (RowActuators.rowShiftWitness s (ShapeCandidate.baseWitness s (shapeWitness s w)))

theorem shiftWitness_value (s : Layout n) (w : (certificate s).witness) :
    (shiftWitness s w).val = shiftTable s w.val := rfl

/-- Every scalar projection reads its agreed column after decoding. The twist
column is transported through its checked exact natural value. -/
theorem scalarAgreement (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters) (f : ScalarField) :
    scalarValue (ShiftEnclosure.scalarWitness s.rowShift.shift (shiftWitness s w)).val f =
      f.valueOf (decodedData s w.val reps D count F) (decodedInstance s w.val X)
        (decodedNumbers s w.val N) (decodedReduction s w.val B) := by
  have same : scalarValue (ShiftEnclosure.scalarWitness s.rowShift.shift (shiftWitness s w)).val f =
      value s w.val f :=
    ShiftEnclosure.scalarData_value s.rowShift.shift _ f
  rw [same]
  cases f <;> first | rfl | exact (decodeTwist_cast (twist_value s w)).symm

theorem scalarBounds (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) (N : CoerciveNumbers)
    (B : ReductionEntries s.rowShift.shift.chart.parameters) :
    ScalarBoundsOn (decodedData s w.val reps D count F) (decodedInstance s w.val X)
      (decodedNumbers s w.val N) (decodedReduction s w.val B) :=
  scalarBoundsOn_of_witness _ _ _ _
    (ShiftEnclosure.scalarWitness s.rowShift.shift (shiftWitness s w))
    (scalarAgreement s w reps D count F X N B)

theorem cellConstants (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (X : Instance.InstanceData s.rowShift.shift.chart.parameters C nE nM) :
    CellConstants.Holds (decodedData s w.val reps D count F) (decodedInstance s w.val X).rowWeightMax :=
  CellConstants.cellConstants_of_witness s (cellWitness s w) reps (ambientData s w.val D) count F

theorem twist_mem {d : ExtendedCertificateData k}
    (ht : d.twist = 1 ∨ d.twist = 2)
    (half : d.twist = 2 → ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries) :
    d.twist = 1 ∨ (d.twist = 2 ∧ ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries) := by
  exact ht.elim Or.inl (fun two => Or.inr ⟨two, half two⟩)

theorem half_mem_of_modeClass {d : ExtendedCertificateData k} {m : ℕ}
    (h : Bridge.IsModeClass d.symmetries m) : ∃ Q, (Q, (1 / 2 : ℝ)) ∈ d.symmetries := by
  obtain ⟨⟨Q, t⟩, hQ, _, ht⟩ := h.twisted
  exact ⟨Q, ht ▸ hQ⟩

end
end AlpogeBuckmaster.Translation.CertificateScalars
