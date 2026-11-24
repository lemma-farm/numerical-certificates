import Translation.AssemblyPotentialNativeRegions
import Translation.InstanceDataReductionNativeInputs
import Translation.InstanceDataReductionSecants
import Translation.ReferenceFarFieldMembers

namespace AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell GivenShape
open CellCalculus AssemblyPotential
open ReferenceInstantiation (chart members)
open private dataMap from Certificate.AppendBlock
open private liftRefs inputRefs from NumericalCertificates.DSL
open private replay_eval from Translation.InstanceDataReduction
open private referenceInput_eval from Translation.InstanceDataReductionSecants
open private fieldWitness from Translation.FourierReferenceCandidate
open private referenceShiftInput_eval referenceHessian_eval reference_shapeParams_zero
  from Translation.ReferenceFarField
noncomputable section

variable (s : Reduction.Layout n width c e m) (a : Sources s P)

private def regionReference := a.reduction.pipeMaps (Reduction.secantReferenceInput s)

private def regionHessian : TensorMap [P,R0,Vec 3] [DefectFields.H3] :=
  ((dataMap (regionReference s a) [R0,Vec 3]).pairMaps (.ret (liftRefs _ (inputRefs [R0,Vec 3])))).pipeMaps
    (FarField.referenceHessian s.base.base.base)

private def regionMean : TensorMap [P,R0,R0] [CMat 3 3] :=
  ((dataMap (regionReference s a) [R0,R0]).pairMaps (.ret (liftRefs _ (inputRefs [R0,R0])))).pipeMaps
    (FarField.referenceMeanCoefficient s.base.base.base)

private def regionLayout : CellChargeBound.Layout P n where
  mesh := (rowLayout s).rowShift.mesh
  walls := CellReduction.recordWalls (a.cells.forReduction s a.reduction)
  charges K i := regionCharge (a.cells.forReduction s a.reduction) K (EntryChargeData.classRow a.cells.chargeKey i.val)
  shift := (rowLayout s).rowShift.shift
  reference := (regionReference s a).pipeMaps (FarField.referenceShiftInput s.base.base.base)
  hessian := regionHessian s a
  meanCoefficient := regionMean s a

/-- The interior physical tests retain the same candidate as the reduction
and cover each row of the existing corner table. -/
def potentialRegionCertificate : Certificate P CellChargeBound.Tests :=
  regionCertificate (a.cells.forReduction s a.reduction) (regionLayout s a)

variable (v : InputLayout s a) (w : Tensor P)

local notation "L" => a.cells.forReduction s a.reduction
local notation "B" => entries s a v.shells v.offset w
local notation "D" => replayData s a w v.reps B
local notation "same" => cellMesh s a w v.reps B

attribute [local irreducible] Region.Mem Reduction.certificate ReferenceInstantiation.certificate
  ShiftEnclosure.referenceAt labelGrad vorticityGradOf knotZeroHess

set_option maxRecDepth 2600 in
set_option maxHeartbeats 1400000 in
/-- The closed-cell physical tests use the passed prefix's exact reference
velocity, knot-zero Hessian and zero Fourier coefficient. -/
theorem InputLayout.potentialRegion_of_pass
    (facts : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (x : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs x.val
        let J := (ProfileField.givenJets c rs x.val).model
        FourierReference.ConjugateKeys P J ∧ FourierReference.FlipKeys P J ∧
          FourierReference.ExactModes P J ∧ FourierReference.HessianWaves P J)
    (reductionPass : IncludedAt (a.data w) (Reduction.certificate s).premise (Reduction.certificate s).conclusion)
    (regionPass : IncludedAt w (potentialRegionCertificate s a).premise (potentialRegionCertificate s a).conclusion) :
    RegionRows L w D same := by
  let t := s.base.base.base
  let ref := Reduction.secantReferenceWitness s ⟨a.data w,reductionPass⟩
  let r := fieldWitness t ref
  let F := ReferenceInstantiation.shape t ref.val
  have readRef : (regionReference s a).eval (.cons w .nil) = .cons ref.val .nil := by
    rw [regionReference, TensorMap.pipeMaps_eval, CellCalculusRecord.projection_tuple, referenceInput_eval]
    rfl
  have hessEq : (D).givenHess = knotZeroHess F.params F.model := rfl
  have order : (D).azimuthOrder = 19 := rfl
  have params := reference_shapeParams_zero t ref
  have model : (ProfileField.givenJets (chart t) (members t) r.val).model = F.model := rfl
  have ⟨conj, flip, modes, waves⟩ := facts (chart t) (members t) r
  let replay := ProfileField.representativeHessians (chart t) (members t) r (fun _ => 0)
  refine regionRows_of_pass L (regionLayout s a) w regionPass D same rfl ?_ ?_ ?_
  · change (D).given = ShiftEnclosure.referenceAt (rowLayout s).rowShift.shift
      ((((regionReference s a).pipeMaps (FarField.referenceShiftInput t)).eval (.cons w .nil)).get .here)
    rw [TensorMap.pipeMaps_eval, readRef, referenceShiftInput_eval]
    rfl
  · intro σ y
    unfold CellChargeBound.hessianTable regionLayout regionHessian
    rw [TensorMap.pipeMaps_eval, replay_eval, readRef]
    change ((FarField.referenceHessian t).eval (.cons ref.val (.cons (FarField.scalar σ)
      (.cons (FarField.vector y) .nil)))).get .here = _
    rw [referenceHessian_eval]
    have eq := ProfileField.givenHessianMap_eval_of_reps (chart t) (members t) r (fun _ => 0) σ y replay
      (params.symm ▸ (show FourierReference.ConjugateKeys F.params F.model from conj))
      (params.symm ▸ (show FourierReference.FlipKeys F.params F.model from flip))
    rw [params, model] at eq
    rw [eq, hessEq]
    rfl
  · intro p
    unfold CellChargeBound.meanTable regionLayout regionMean FarField.planeInput
    rw [TensorMap.pipeMaps_eval, replay_eval, readRef]
    change ((FarField.referenceMeanCoefficient t).eval (FarField.planeInput ref.val p)).get .here = _
    exact (FarField.referenceMeanCoefficient_matches t ref p replay conj flip modes waves).trans
      (congrArg₂ (fun m H (i : Coord [3,3]) =>
        labelGrad m (0,0) (vorticityGradOf H) p (i 0,i 1)) order hessEq).symm

end
end AlpogeBuckmaster.Translation.InstanceData.Reduction.Native
