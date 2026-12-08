import Certificate.ReferenceFarField
import Translation.ReferenceInstantiation
import Translation.FourierReferenceCandidate
import Translation.ProfileHessian
import Translation.FarField

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellReduction.Instantiation CellCalculus Assembly
open ReferenceInstantiation (chart members)
open private shapeTableInput from Certificate.ReferenceFarField
open private referenceInput_eval from Translation.ReferenceInstantiationData
open private shiftInput_eval from Translation.CellConstants
open private fieldWitness given_eq from Translation.FourierReferenceCandidate
open private meanInputs from Translation.ProfileHessian

noncomputable section

private theorem shapeTableInput_eval (s : InstantiationCandidate.Layout n) (w : Tensor (ReferenceInstantiation.Data s)) :
    (shapeTableInput s).eval (.cons w .nil) = .cons (ReferenceInstantiation.cellData s w) .nil := by
  unfold shapeTableInput
  erw [TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  rfl

private theorem referenceShiftInput_eval (s : InstantiationCandidate.Layout n) (w : Tensor (ReferenceInstantiation.Data s)) :
    (referenceShiftInput s).eval (.cons w .nil) =
      .cons (InstantiationCandidate.shiftTable s (ReferenceInstantiation.baseData s w)) .nil := by
  rw [referenceShiftInput, TensorMap.pipeMaps_eval, shapeTableInput_eval, shiftInput_eval]
  rfl

private theorem referenceWalls_eval (s : InstantiationCandidate.Layout n) (w : Tensor (ReferenceInstantiation.Data s)) :
    (referenceWalls s).eval (.cons w .nil) =
      .cons (RowFamily.meshData s.base.base.rowShift.rows
        (RowShift.rowData s.base.base.rowShift (RowActuators.rowData s.base.base
          (ShapeCandidate.baseData s.base.base (ReferenceInstantiation.cellData s w))))) .nil := by
  rw [referenceWalls, TensorMap.pipeMaps_eval, shapeTableInput_eval,
    TensorMap.pipeMaps_eval, TensorMap.pipeMaps_eval]
  rfl

private theorem referenceHessian_eval (s : InstantiationCandidate.Layout n)
    (w : (ReferenceInstantiation.certificate s).witness) (σ : ℝ) (y : Space) :
    (referenceHessian s).eval (.cons w.val (.cons (scalar σ) (.cons (vector y) .nil))) =
      (ProfileField.givenHessianMap (chart s) (members s)).eval
        (ProfileField.hessianInputs (chart s) (members s) (fieldWitness s w).val (fun _ => 0) σ y) := by
  rw [referenceHessian, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (ProfileField.givenHessianMap (chart s) (members s)).eval
    (((ReferenceInstantiation.referenceInput s).eval (.cons w.val .nil)).append
      (.cons (fun _ => 0) (.cons (scalar σ) (.cons (vector y) .nil)))) = _
  rw [referenceInput_eval]
  rfl

private theorem referenceMeanCoefficient_eval (s : InstantiationCandidate.Layout n)
    (w : (ReferenceInstantiation.certificate s).witness) (p : ℝ × ℝ) :
    (referenceMeanCoefficient s).eval (planeInput w.val p) =
      (ProfileField.meanVorticityMap (chart s) (members s)).eval
        (.cons (fieldWitness s w).val (.cons (fun _ => 0) (.cons (scalar p.1) (.cons (scalar p.2) .nil)))) := by
  rw [referenceMeanCoefficient, TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
  change (ProfileField.meanVorticityMap (chart s) (members s)).eval
    (((ReferenceInstantiation.referenceInput s).eval (.cons w.val .nil)).append
      (.cons (fun _ => 0) (.cons (scalar p.1) (.cons (scalar p.2) .nil)))) = _
  rw [referenceInput_eval]
  rfl

private theorem reference_shapeParams_zero (s : InstantiationCandidate.Layout n)
    (w : (ReferenceInstantiation.certificate s).witness) :
    ProfileField.movedShapeParams (chart s) (members s) (fieldWitness s w).val (fun _ => 0) =
      (ReferenceInstantiation.shape s w.val).params := by
  change ProfileField.movedShapeParams (chart s) (members s) (fieldWitness s w).val (fun _ => 0) =
    ProfileField.shapeParams (chart s) (members s) (fieldWitness s w).val
  simp [ProfileField.movedShapeParams, movedParams, phaseRate]

attribute [local irreducible] labelGrad vorticityGradOf knotZeroHess

/-- The mean coefficient is evaluated from the zero-parameter reference
at every plane point, using the same packed reference returned by the decoder. -/
theorem referenceMeanCoefficient_matches (s : InstantiationCandidate.Layout n)
    (w : (ReferenceInstantiation.certificate s).witness) (p : ℝ × ℝ)
    (replay : ProfileField.RepresentativeHessians (chart s) (members s) (fieldWitness s w) (fun _ => 0))
    (conj : FourierReference.ConjugateKeys (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (flip : FourierReference.FlipKeys (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (modes : FourierReference.ExactModes (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (waves : FourierReference.HessianWaves (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model) :
    let F := ReferenceInstantiation.shape s w.val
    ((referenceMeanCoefficient s).eval (planeInput w.val p)).get .here =
      fun a => labelGrad 19 (0,0) (vorticityGradOf (knotZeroHess F.params F.model)) p (a 0,a 1) := by
  intro F
  rw [referenceMeanCoefficient_eval]
  let r := fieldWitness s w
  have params := reference_shapeParams_zero s w
  have model : (ProfileField.givenJets (chart s) (members s) r.val).model = F.model := rfl
  have eq := ProfileField.meanVorticityMap_eval_of_reps (chart s) (members s) r (fun _ => 0) p replay
    (params.symm ▸ conj) (params.symm ▸ flip) (params.symm ▸ modes) (params.symm ▸ waves)
  rw [params, model] at eq
  change ((ProfileField.meanVorticityMap (chart s) (members s)).eval
    (meanInputs (chart s) (members s) r.val (fun _ => 0) p)).get .here = _
  exact congrArg (fun x : Tuple Tensor [CMat 3 3] => x.get .here) eq

/-- The selected reference projection fixes the mesh, velocity, Hessian, and
zero mode of the same decoded cell data. -/
theorem evaluatorLinks_of_reference (s : InstantiationCandidate.Layout n)
    (input : TensorMap [CVec width] [ReferenceInstantiation.Data s])
    (b : ReferenceBounds width c e m) (parent : Tensor (CVec width))
    (w : (ReferenceInstantiation.certificate s).witness)
    (shared : input.eval (.cons parent .nil) = .cons w.val .nil)
    (reps : Finset (ℤ × ℤ))
    (ambient : CellLayerData s.base.base.rowShift.shift.chart.parameters C e m)
    (count : ambient.mesh.count = n)
    (agree : ProfileField.AgreesWithPaper (chart s) (members s) (fieldWitness s w).val)
    (replay : ProfileField.RepresentativeHessians (chart s) (members s) (fieldWitness s w) (fun _ => 0))
    (conj : FourierReference.ConjugateKeys (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (flip : FourierReference.FlipKeys (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (modes : FourierReference.ExactModes (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (waves : FourierReference.HessianWaves (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model) :
    EvaluatorLinks (onReference s input b) parent
      (ReferenceInstantiation.decodedData s w.val reps ambient count) := by
  let d := ReferenceInstantiation.decodedData s w.val reps ambient count
  let F := ReferenceInstantiation.shape s w.val
  let r := fieldWitness s w
  have params := reference_shapeParams_zero s w
  have modelEq : (ProfileField.givenJets (chart s) (members s) r.val).model = F.model := rfl
  have hessEq : d.givenHess = knotZeroHess F.params F.model := rfl
  have order : d.azimuthOrder = 19 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change d.mesh = CellMesh.decodeMesh s.base.base.rowShift.mesh
      (((input.pipeMaps (referenceWalls s)).eval (.cons parent .nil)).get .here)
    rw [TensorMap.pipeMaps_eval, shared, referenceWalls_eval]
    rfl
  · change d.given = ShiftEnclosure.referenceAt s.base.base.rowShift.shift
      (((input.pipeMaps (referenceShiftInput s)).eval (.cons parent .nil)).get .here)
    rw [TensorMap.pipeMaps_eval, shared, referenceShiftInput_eval]
    have same := given_eq s w reps ambient count agree
    have raw := ShiftEnclosure.referenceAt_eq s.base.base.rowShift.shift
      (InstantiationCandidate.shiftTable s (ReferenceInstantiation.baseData s w.val)) agree
    exact same.trans raw.symm
  · intro p _ σ θ
    let y := CellCert.CellAnalysis.cylPoint p.1 θ p.2
    change hessianTable (onReference s input b) parent σ y = _
    unfold hessianTable onReference
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change ((referenceHessian s).eval ((input.eval (.cons parent .nil)).append
      (.cons (scalar σ) (.cons (vector y) .nil)))).get .here =
        FarFieldVort.hessianTensor (DefectFields.hessian (d.givenHess σ y))
    rw [shared]
    change ((referenceHessian s).eval (.cons w.val (.cons (scalar σ) (.cons (vector y) .nil)))).get .here = _
    rw [referenceHessian_eval]
    have eq := ProfileField.givenHessianMap_eval_of_reps (chart s) (members s) r (fun _ => 0) σ y replay
      (params.symm ▸ conj) (params.symm ▸ flip)
    rw [params, modelEq] at eq
    rw [eq, hessEq]
    rfl
  · intro p _
    unfold meanTable onReference
    rw [TensorMap.pipeMaps_eval, TensorMap.pairMaps_eval, TensorMap.pipeMaps_eval]
    change ((referenceMeanCoefficient s).eval ((input.eval (.cons parent .nil)).append
      (.cons (scalar p.1) (.cons (scalar p.2) .nil)))).get .here =
        fun a => labelGrad d.azimuthOrder (0,0) (vorticityGradOf d.givenHess) p (a 0,a 1)
    rw [shared]
    change ((referenceMeanCoefficient s).eval (planeInput w.val p)).get .here = _
    exact (referenceMeanCoefficient_matches s w p replay conj flip modes waves).trans
      (congrArg₂ (fun m H (a : Coord [3,3]) =>
        labelGrad m (0,0) (vorticityGradOf H) p (a 0,a 1)) order hessEq).symm

/-- Soundness of the far-field checks on the same input as the decoded
reference. The shared projection can select the reference prefix of a
larger packed candidate. -/
theorem farFieldConditions_of_reference_replays (s : InstantiationCandidate.Layout n)
    (input : TensorMap [CVec width] [ReferenceInstantiation.Data s]) (b : ReferenceBounds width c e m)
    (w : (ReferenceInstantiation.certificate s).witness)
    (v : (FarField.certificate (onReference s input b)).witness)
    (shared : input.eval (.cons v.val .nil) = .cons w.val .nil)
    (reps : Finset (ℤ × ℤ)) (ambient : CellLayerData s.base.base.rowShift.shift.chart.parameters C e m)
    (count : ambient.mesh.count = n)
    (agree : ProfileField.AgreesWithPaper (chart s) (members s) (fieldWitness s w).val)
    (replay : ProfileField.RepresentativeHessians (chart s) (members s) (fieldWitness s w) (fun _ => 0))
    (conj : FourierReference.ConjugateKeys (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (flip : FourierReference.FlipKeys (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (modes : FourierReference.ExactModes (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model)
    (waves : FourierReference.HessianWaves (ReferenceInstantiation.shape s w.val).params
      (ReferenceInstantiation.shape s w.val).model) :
    FarFieldConditions (withExteriorCharges (onReference s input b) v.val
      (ReferenceInstantiation.decodedData s w.val reps ambient count))
      (decode (onReference s input b) v.val) :=
  farFieldConditions_of_witness (onReference s input b) v _
    (evaluatorLinks_of_reference s input b v.val w shared reps ambient count agree replay conj flip modes waves)

end
end AlpogeBuckmaster.Translation.FarField
