import Translation.CellReductionInstalledModel
import Translation.CellReductionModelChecks
import Translation.InstanceDataReductionEval

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode DefectFields Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem
open Breakdown.CertCell.CellCalculus (ownSolid)
open FourierReference
open private read_pipe from Translation.CellReduction
open private applyAt applyAt_eval referenceSlot_eq from Translation.CellReductionReference
open private reference_sample from Auxiliary.FrozenEnclosureSamples
open private wallInput_read from Translation.InstanceDataReductionEvalArgs
open private given_eq fieldWitness from Translation.FourierReferenceCandidate
open private mesh_at from Translation.CellReductionCharges
open private one from Translation.AppendBlock
open private referenceVelocity from Translation.CellReductionInstalledModel
noncomputable section

variable {n width c e m extra : ℕ} {s : InstanceData.Reduction.Layout n width c e m}
local notation "k" => InstanceData.Reduction.parameters s

attribute [local irreducible] InstanceData.Reduction.certificate
  ShiftEnclosure.referenceField ShiftEnclosure.referenceAt

private theorem referenceVelocity_eval_raw (t : ShiftEnclosure.Layout)
    (v : Tensor (ShiftEnclosure.Data t)) (σ : ℝ) (y : Space) :
    (referenceVelocity t).eval (.cons v (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))) =
      .cons (ShiftEnclosure.vectorTensor (ShiftEnclosure.referenceAt t v σ y)) .nil := by
  rw [referenceVelocity, TensorMap.pipeMaps_eval]
  refine Eq.trans (congrArg (ShiftEnclosure.referenceField t).eval ?_) (reference_sample t v σ y)
  rfl

set_option maxHeartbeats 650000 in
private theorem referenceVelocity_eval (s : InstanceData.Reduction.Layout n width c e m) (extra : ℕ)
    (w : Tensor (Data s extra)) (σ : ℝ) (y : Space) :
    (installedModelLayout s extra).velocity.eval (AdjointDefectEnclosure.fieldPoint w σ y) =
      let ref := reductionChargeFields s extra
      .cons (ShiftEnclosure.vectorTensor (ShiftEnclosure.referenceAt ref.shift (read ref.reference w) σ y)) .nil := by
  let r := reductionChargeFields s extra
  change (applyAt r.reference [R0,Vec 3] (referenceVelocity r.shift)).eval
    (.cons w (.cons (fun _ => σ) (.cons (ShiftEnclosure.vectorTensor y) .nil))) = _
  rw [applyAt_eval]
  exact referenceVelocity_eval_raw r.shift (read r.reference w) σ y

set_option maxRecDepth 2400 in
set_option maxHeartbeats 1250000 in
theorem installedModel_agreement (w : Tensor (Data s extra))
    (v : (InstanceData.Reduction.certificate s).witness)
    (vu : v.val = read (reductionInput s extra) w)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData k (Fin c) e m) (count : D.mesh.count = n) (B : ReductionEntries k)
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (regular : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
      DifferentiableKeys (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (fourier : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
      let A := ProfileField.shapeParams c rs v.val
      let F := (ProfileField.givenJets c rs v.val).model
      ConjugateKeys A F ∧ FlipKeys A F) :
    Model.Agreement (installedData s extra w reps D count B) (installedModelLayout s extra) w := by
  let d := installedData s extra w reps D count B
  let u := read (reductionInput s extra) w
  let t := s.base.base.base
  let ref := InstanceData.Reduction.secantReferenceWitness s v
  let profile := fieldWitness t ref
  let F := ReferenceInstantiation.shape t ref.val
  let r := reductionChargeFields s extra
  have model := installedModel_eq s extra w
  have walls : read (installedModelLayout s extra).walls w = InstanceData.Reduction.wallData s u := by
    change read ((reductionInput s extra).pipeMaps (InstanceData.Reduction.wallInput s)) w = _
    rw [read_pipe]
    exact wallInput_read s u
  have sameHess : d.givenHess = knotZeroHess F.params F.model := by
    unfold d installedData F
    rw [← vu]
    rfl
  have sameVel : d.given = ShiftEnclosure.referenceAt r.shift (read r.reference w) :=
    (congrArg (ShiftEnclosure.referenceAt r.shift) (referenceSlot_eq s extra w)).symm
  have dShape : d.given = shapeInfoField F.params F.model := by
    have back : (ReferenceInstantiation.decodedData t ref.val reps D count).given = d.given := by
      unfold d installedData
      rw [← vu]
      rfl
    exact back.symm.trans (given_eq t ref reps D count (agree _ _ profile))
  obtain ⟨conj, flip⟩ := fourier _ _ profile
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have same := InstanceData.Reduction.decodedMesh_eq s u reps D count B
    change CellMesh.decodeBox (read (installedModelLayout s extra).walls w) = d.mesh.box
    rw [walls]
    funext K
    exact (mesh_at same.symm K).1
  · intro K
    exact installedModelError_eq s extra w reps D count B K
  · intro K σ y hy
    unfold Model.modelRead
    change CellModelSplit.modelEval s.model (read (installedModel s extra) w)
      (read (installedModelLayout s extra).walls w) K ProfileKey.azimuthOrder σ y = _
    rw [model, walls]
    exact InstanceData.Reduction.cellEvaluate_ownSolid s u reps D count B K σ y hy
  · intro σ y
    rw [referenceVelocity_eval s extra w σ y]
    exact congrArg (fun f : ℝ → Space → Space => Tuple.cons (ShiftEnclosure.vectorTensor (f σ y)) .nil) sameVel.symm
  · intro K σ y hy
    rw [sameHess]
    let result := (installedModelLayout s extra).hessian.eval (AdjointDefectEnclosure.fieldPoint w σ y)
    change result = _
    rw [one result]
    exact congrArg (fun h : Tensor H3 => Tuple.cons h .nil)
      (reductionHessian_eval s extra w v vu conj flip σ y)
  · intro K σ y hy
    rw [dShape]
    change DifferentiableAt ℝ (realPartVec ∘ fun z =>
      ∑ κ ∈ F.model.keys, keyVector F.params κ (F.model.amp κ) σ z) y
    apply realPartVec.differentiableAt.comp
    exact (HasFDerivAt.fun_sum fun κ hk => (regular _ _ profile κ hk σ y).hasFDerivAt).differentiableAt


end
end AlpogeBuckmaster.Translation.CellReduction
