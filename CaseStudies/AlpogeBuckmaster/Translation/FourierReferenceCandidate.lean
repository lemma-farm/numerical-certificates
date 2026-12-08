import Translation.FourierReference
import Translation.ReferenceInstantiation
import Certificate.FourierReference
import Translation.FourierReferenceTensor

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape Breakdown.CoerciveWeak
open Breakdown.CellReduction.Instantiation
open InstantiationCandidate (Layout)
open private referenceInput_eval from Translation.ReferenceInstantiationData
open private mem_harmonics_of_mem from Translation.ShapeValues
open Classical
noncomputable section

/-- The three Fourier formulas for the reference installed in the cell data. -/
structure ReferenceModes (d : CellLayerData k C nE nM) (F : GivenShapeEntry k) : Prop where
  velocity : ∀ ξ σ y, modeVel ξ d.given σ y =
    ∑ κ ∈ matchingKeys 19 F.model ξ, keyVector F.params κ (F.model.amp κ) σ y
  gradient : ∀ ξ σ y ij, modeGrad ξ (gradField d.given) σ y ij =
    ∑ κ ∈ matchingKeys 19 F.model ξ,
      fderiv ℝ (keyVector F.params κ (F.model.amp κ) σ) y (unitVector ij.2) ij.1
  hessian : ∀ ξ σ y ijl, modeSecondDeriv ξ d.givenHess σ y ijl =
    if KnotZero.planeOf y ∈ mirrorKnots F.params F.model then 0 else
      ∑ κ ∈ matchingKeys 19 F.model ξ, keyHess F.params κ (F.model.amp κ) σ y
        (unitVector ijl.2.1) (unitVector ijl.2.2) ijl.1

theorem referenceModes_of_fields (d : CellLayerData k C nE nM) (F : GivenShapeEntry k)
    (azimuth : F.params.azimuthOrder = 19) (given : d.given = shapeInfoField F.params F.model)
    (hess : d.givenHess = knotZeroHess F.params F.model) (modes : ExactModes F.params F.model) :
    ReferenceModes d F := by
  constructor
  · intro ξ σ y
    simpa only [azimuth, given] using modes.velocity ξ σ y
  · intro ξ σ y ij
    simpa only [azimuth, given] using modes.gradient ξ σ y ij
  · intro ξ σ y ijl
    simpa only [azimuth, hess] using modes.hessian ξ σ y ijl

private def fieldWitness (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) :
    (ProfileField.certificate (ReferenceInstantiation.chart s) (ReferenceInstantiation.members s)).witness :=
  let row := ReferenceInstantiation.rowLayout s
  let cell := ReferenceInstantiation.cellWitness s w
  let base := ShapeCandidate.baseWitness row (CellConstants.shapeWitness row cell)
  let shift := RowShift.shiftWitness row.rowShift (RowActuators.rowShiftWitness row base)
  ShiftEnclosure.referenceWitness row.rowShift.shift shift

private theorem given_eq (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM)
    (count : D.mesh.count = n)
    (agree : ProfileField.AgreesWithPaper (ReferenceInstantiation.chart s) (ReferenceInstantiation.members s)
      (fieldWitness s w).val) :
    let d := ReferenceInstantiation.decodedData s w.val reps D count
    let f := ReferenceInstantiation.shape s w.val
    d.given = shapeInfoField f.params f.model :=
  ShiftEnclosure.referenceAt_eq (ReferenceInstantiation.rowLayout s).rowShift.shift
    (InstantiationCandidate.shiftTable s (ReferenceInstantiation.baseData s w.val)) agree

set_option maxHeartbeats 800000 in
/-- The Fourier formulas use the reference jets projected from the same
certificate as the decoded cell data. -/
theorem referenceModes_of_witness
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n) :
    ReferenceModes (ReferenceInstantiation.decodedData s w.val reps D count)
      (ReferenceInstantiation.shape s w.val) := by
  let ref := fieldWitness s w
  exact referenceModes_of_fields _ _ rfl (given_eq s w reps D count (agree _ _ ref)) rfl (modes _ _ ref)

set_option maxHeartbeats 800000 in
/-- The decoded harmonic sets already contain all reference modes, so the
pointwise expansion uses the same sets as the enclosure inequalities. -/
theorem reference_harmonics_span
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        VelocityFormula (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (q : Fin s.base.base.rowShift.shift.chart.parameters → ℝ) (σ : ℝ) (y : Space) (i : Fin 3) :
    let d := ReferenceInstantiation.decodedData s w.val reps D count
    d.given σ y i = ∑ ξ ∈ (d.bounds q).harmonics, (modeVel ξ d.given σ y i).re := by
  intro d
  let ref := fieldWitness s w
  let f := ReferenceInstantiation.shape s w.val
  let row := ReferenceInstantiation.rowLayout s
  let cell := ReferenceInstantiation.cellData s w.val
  let t := row.rowShift.shift
  let a := ShapeCandidate.shapeData row cell
  have cover : harmonicsOf f.params.azimuthOrder f.model ⊆ (d.bounds q).harmonics := by
    intro ξ hξ
    change ξ ∈ ShapeValues.harmonics t a reps
    apply mem_harmonics_of_mem t a reps
    refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
    have eq : ShapeValues.referenceHarmonics t a = harmonicsOf f.params.azimuthOrder f.model := by
      unfold ShapeValues.referenceHarmonics
      rw [ShapeCandidate.shift_eq]
      rfl
    exact eq ▸ hξ
  rw [given_eq s w reps D count (agree _ _ ref)]
  exact velocity_span f.params f.model (velocity _ _ ref) (d.bounds q).harmonics cover σ y i

set_option maxHeartbeats 800000 in
/-- Evaluate one velocity coefficient from the packed cell candidate, with
the physical harmonic and Cartesian component specified independently. -/
theorem referenceVelocityMap_modeVel
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J)
    (s : Layout n) (w : (ReferenceInstantiation.certificate s).witness) (reps : Finset (ℤ × ℤ))
    (D : CellLayerData s.base.base.rowShift.shift.chart.parameters C nE nM) (count : D.mesh.count = n)
    (ξ : Harmonic) (σ : ℝ) (y : Space) (i : Fin 3) :
    let d := ReferenceInstantiation.decodedData s w.val reps D count
    ((referenceVelocityMap s ξ).eval
      (.cons w.val (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil)))).get .here
      (vecCoord i) = modeVel ξ d.given σ y i := by
  intro d
  let c := ReferenceInstantiation.chart s
  let rs := ReferenceInstantiation.members s
  let ref := fieldWitness s w
  have base : ProfileField.movedShapeParams c rs ref.val (fun _ => 0) = ProfileField.shapeParams c rs ref.val := by
    simp [ProfileField.movedShapeParams, movedParams, phaseRate]
  have facts := velocity c rs ref
  change VelocityFormula (ProfileField.shapeParams c rs ref.val) _ ∧ _ at facts
  rw [← base] at facts
  have eq := velocityMap_modeVel c rs ref (fun _ => 0) ξ σ y i facts.1 facts.2.1 facts.2.2
  rw [base] at eq
  rw [referenceVelocityMap, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change ((velocityMap c rs ξ).eval (((ReferenceInstantiation.referenceInput s).eval (.cons w.val .nil)).append
    (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))))).get .here
    (vecCoord i) = _
  rw [referenceInput_eval, given_eq s w reps D count (agree _ _ ref)]
  exact eq

end
end AlpogeBuckmaster.Translation.FourierReference
