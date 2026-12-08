import Translation.ShapeCandidateData
import Translation.ShapeCandidateProjections

namespace AlpogeBuckmaster.Translation.ShapeCandidate
open NumericalCertificates RealNode
open RowActuators (Layout)
open Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation Breakdown.CellLayerSystem
noncomputable section

attribute [local irreducible] baseData shapeData RowActuators.shiftTable ShapeValues.shiftData
  ShapeValues.periodAt ShapeValues.harmonics ShapeValues.referenceHarmonics
  ShiftEnclosure.familyAt ShiftEnclosure.referenceAt

private theorem shape_facts_congr (A d : CellLayerData k C nE nM) (h : ShapeValuesFacts A)
    (params : d.cert.params = A.cert.params) (weight : d.cert.weight = A.cert.weight)
    (period : d.cert.period = A.cert.period) (weightFn : d.cert.weightFn = A.cert.weightFn)
    (labels : d.givenLabels = A.givenLabels)
    (harmonics : ∀ q, (d.bounds q).harmonics = (A.bounds q).harmonics) : ShapeValuesFacts d := by
  have member {q} (hq : q ∈ d.cert.params) : q ∈ A.cert.params := params ▸ hq
  refine ⟨?_,weight.symm ▸ h.weight_pos,?_,?_,?_,?_,?_⟩
  · intro q hq
    rw [period]
    exact h.period_pos q (member hq)
  · intro y
    rw [weightFn,weight]
    exact h.weight_const y
  · intro q hq β hβ
    rw [harmonics q] at hβ ⊢
    exact h.harmonics_neg q (member hq) β hβ
  · intro q hq
    rw [harmonics q]
    exact h.harmonics_zero q (member hq)
  · intro q hq β hβ
    rw [harmonics q] at hβ ⊢
    exact h.harmonics_flip q (member hq) β hβ
  · intro q hq
    rw [labels,harmonics q]
    exact h.labels_in q (member hq)

private theorem partial_params (s : Layout n) (w : Tensor (RowActuators.Data s))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    (RowActuators.partialData s w D count F).cert.params =
      (ShiftEnclosure.withParameters s.rowShift.shift (RowActuators.shiftTable s w) D.cert).params := by
  unfold ExtendedCertificateData.params
  rfl

private theorem shape_params (t : ShiftEnclosure.Layout) (v : Tensor (ShapeValues.Data t))
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData t.chart.parameters C nE nM) :
    (ShapeValues.withShapeValues t v reps D).cert.params =
      (ShiftEnclosure.withParameters t (ShapeValues.shiftData t v) D.cert).params := by
  unfold ExtendedCertificateData.params
  rfl

private theorem parameter_domain (t : ShiftEnclosure.Layout) (v : Tensor (ShiftEnclosure.Data t))
    (A B : ExtendedCertificateData t.chart.parameters) :
    (ShiftEnclosure.withParameters t v A).params = (ShiftEnclosure.withParameters t v B).params := by
  simp only [ShiftEnclosure.withParameters,ExtendedCertificateData.params]

private theorem baseWitness_val (s : Layout n) (w : (certificate s).witness) :
    (baseWitness s w).val = baseData s w.val := rfl

private theorem shapeWitness_val (s : Layout n) (w : (certificate s).witness) :
    (shapeWitness s w).val = shapeData s w.val := rfl

attribute [local irreducible] baseWitness shapeWitness

private def witnessAt {cert : Certificate P T} (w : cert.witness) {v : Tensor P}
    (eq : w.val = v) : cert.witness := ⟨v,eq ▸ w.property⟩

private theorem shape_facts_from (s : Layout n) (b : Tensor (RowActuators.Data s))
    (u : Tensor (ShapeValues.Data s.rowShift.shift)) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters)
    (table : ShapeValues.shiftData s.rowShift.shift u = RowActuators.shiftTable s b) :
    let A := ShapeValues.withShapeValues s.rowShift.shift u reps D
    ShapeValuesFacts A → ShapeValuesFacts (RowActuators.partialData s b A count F) := by
  intro A shape
  let t := s.rowShift.shift
  let v := RowActuators.shiftTable s b
  let d := RowActuators.partialData s b A count F
  have params : d.cert.params = A.cert.params := by
    exact (partial_params s b A count F).trans
      ((parameter_domain t v A.cert D.cert).trans
        ((congrArg (fun u => (ShiftEnclosure.withParameters t u D.cert).params) table.symm).trans
          (shape_params t u reps D).symm))
  obtain ⟨rowWeight,period,weightFn,labels,harmonics⟩ := RowActuators.partialData_shapeFields s b A count F
  have shapeWeight := ShapeValues.withShapeValues_weight t u reps D
  have weight : d.cert.weight = A.cert.weight := rowWeight.trans
    ((congrArg (fun u => ShiftEnclosure.packedEntry u 0 ScalarField.weight.column) table.symm).trans shapeWeight.symm)
  exact shape_facts_congr A d shape params weight period weightFn labels harmonics

private theorem shape_facts (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) :
    ShapeValuesFacts (decodedData s w.val reps D count F) := by
  let checked := witnessAt (shapeWitness s w) (shapeWitness_val s w)
  exact shape_facts_from s (baseData s w.val) (shapeData s w.val) reps D count F (shift_eq s w.val)
    (ShapeValues.shapeValuesFacts_of_witness s.rowShift.shift checked reps D)

private theorem insert_shape {A B C S D E F G : Prop}
    (base : A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G) (shape : S) : A ∧ B ∧ C ∧ S ∧ D ∧ E ∧ F ∧ G :=
  ⟨base.1,base.2.1,base.2.2.1,shape,base.2.2.2⟩

/-- The strict frequency, weight and harmonic facts hold on the same paper
data as the row, actuator, profile, shift and coercivity facts. -/
theorem shapeCandidate_of_witness
    (regularity : ∀ J : GivenJetData, IsGivenJetData J → IsTimeFieldData J.model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (F : GivenShapeEntry s.rowShift.shift.chart.parameters) (N : CoerciveNumbers) :
    let d := decodedData s w.val reps D count F
    let b := baseData s w.val
    let v := RowActuators.shiftTable s b
    let p := ShiftEnclosure.decodeProfile s.rowShift.shift v
    let ν := ShiftEnclosure.withCoercivityNumbers s.rowShift.shift v N
    d.azimuthOrder = 19 ∧
    Instance.IsRowInstance d (RowInstance.weightCap s.rowShift (RowActuators.rowData s b)) ∧
    ActuatorSupportFacts d (ActuatorSupport.shapeEntry (RowActuators.supportLayout s) b F)
      (ActuatorSupport.supportRadius (RowActuators.supportLayout s) b) ∧
    ShapeValuesFacts d ∧
    IsProfileShapeEntry d p ∧ ShiftNumbersBounded d p (ShiftEnclosure.decodeShift s.rowShift.shift v) ∧
    Real.sqrt ((1 + ν.epsSup + ν.epsGradSup / Real.sqrt d.cert.weight)^2 / d.coercivity +
      ν.ratio / (d.pieces 0).cμ) / Real.sqrt d.coercivity ≤ d.cert.coerciveL2 ∧
    Real.sqrt (d.pinWeight / d.coercivity) ≤ d.cert.coercivePin := by
  intro d b v p ν
  let A := ShapeValues.withShapeValues s.rowShift.shift (shapeData s w.val) reps D
  let checked := witnessAt (baseWitness s w) (baseWitness_val s w)
  have base := RowActuators.partialCandidate_of_witness regularity agree s checked A count F N
  exact insert_shape base (shape_facts s w reps D count F)

end
end AlpogeBuckmaster.Translation.ShapeCandidate
