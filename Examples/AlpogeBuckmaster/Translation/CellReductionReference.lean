import Translation.CellReductionCharges
import Translation.InstanceDataReductionSecants
import Translation.ReferenceFarField
import Translation.ProfileHessianMembers

namespace AlpogeBuckmaster.Translation.CellReduction
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CellCert.CellAnalysis (cylPoint)
open Breakdown.CertCell.CellCalculus (vorticityGradOf IsChargeBound)
open Breakdown.CertCell.GivenShape (knotZeroHess)
open Breakdown.CellReduction.Instantiation
open Breakdown.CellLayerSystem
open FarField (scalar vector planeInput)
open InstanceData.Reduction (Layout)
open CellCalculusRecord (FiniteLayout)
open private dataMap from Certificate.AppendBlock
open private read_pipe from Translation.CellReduction
open private liftRefs inputRefs from NumericalCertificates.DSL
open private replay_eval from Translation.InstanceDataReduction
open private shiftInput_eval from Translation.CellConstants
open private fieldWitness from Translation.FourierReferenceCandidate
open private referenceHessian_eval reference_shapeParams_zero
  from Translation.ReferenceFarField
noncomputable section

set_option maxHeartbeats 1500000

attribute [local irreducible] labelGrad vorticityGradOf knotZeroHess

def packedReference (s : Layout n width c e m) (extra : ℕ) :
    TensorMap [Data s extra] [ReferenceInstantiation.Data s.base.base.base] :=
  (reductionInput s extra).pipeMaps (InstanceData.Reduction.secantReferenceInput s)

private def applyAt (view : TensorMap [P] [A]) (tail : List TensorTy)
    (f : TensorMap (A :: tail) [B]) : TensorMap (P :: tail) [B] :=
  ((dataMap view tail).pairMaps (.ret (liftRefs _ (inputRefs tail)))).pipeMaps f

private theorem applyAt_eval (view : TensorMap [P] [A]) (tail : List TensorTy)
    (f : TensorMap (A :: tail) [B]) (w : Tensor P) (query : Tuple Tensor tail) :
    (applyAt view tail f).eval (.cons w query) = f.eval (.cons (read view w) query) := by
  rw [applyAt, TensorMap.pipeMaps_eval, replay_eval]
  rfl

/-- All three evaluator slots are projections from the earlier reduction
prefix of the combined cell witness. -/
def reductionChargeFields (s : Layout n width c e m) (extra : ℕ) : ChargeFields (Data s extra) where
  shift := (InstanceData.Reduction.rowLayout s).rowShift.shift
  reference := (reductionInput s extra).pipeMaps
    ((InstanceScalars.shapeInput s).pipeMaps (ShapeCandidate.shiftInput (InstanceData.Reduction.rowLayout s)))
  hessian := applyAt (packedReference s extra) [R0,Vec 3] (FarField.referenceHessian s.base.base.base)
  meanCoefficient := applyAt (packedReference s extra) [R0,R0] (FarField.referenceMeanCoefficient s.base.base.base)

private theorem packedReference_eq (s : Layout n width c e m) (extra : ℕ) (w : Tensor (Data s extra)) :
    read (packedReference s extra) w =
      InstanceData.ReductionView.referenceData s.base s.model (read (reductionInput s extra) w) := by
  rw [packedReference, read_pipe]
  unfold read
  simp only [InstanceData.Reduction.secantReferenceInput, InstanceData.Reduction.potentialInput,
    TensorMap.pipeMaps_eval]
  rfl

private theorem referenceSlot_eq (s : Layout n width c e m) (extra : ℕ) (w : Tensor (Data s extra)) :
    read (reductionChargeFields s extra).reference w =
      let u := read (reductionInput s extra) w
    RowActuators.shiftTable (InstanceData.Reduction.rowLayout s)
      (ShapeCandidate.baseData (InstanceData.Reduction.rowLayout s)
        (ReductionScalars.baseShape s.base (InstanceData.Reduction.root s u))) := by
  change read ((reductionInput s extra).pipeMaps ((InstanceScalars.shapeInput s).pipeMaps
    (ShapeCandidate.shiftInput (InstanceData.Reduction.rowLayout s)))) w = _
  rw [read_pipe]
  unfold read
  rw [TensorMap.pipeMaps_eval, InstanceScalars.shapeInput_eval, shiftInput_eval]
  rfl

/-- The physical Hessian is the knot-zero Hessian of the original reference
at every Cartesian point, including its axis and join points. -/
theorem reductionHessian_eval (s : Layout n width c e m) (extra : ℕ) (w : Tensor (Data s extra))
    (v : (InstanceData.Reduction.certificate s).witness) (same : v.val = read (reductionInput s extra) w)
    (conj : let t := s.base.base.base
      let ref := InstanceData.Reduction.secantReferenceWitness s v
      let F := ReferenceInstantiation.shape t ref.val
      FourierReference.ConjugateKeys F.params F.model)
    (flip : let t := s.base.base.base
      let ref := InstanceData.Reduction.secantReferenceWitness s v
      let F := ReferenceInstantiation.shape t ref.val
      FourierReference.FlipKeys F.params F.model)
    (σ : ℝ) (y : Space) :
    let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
    ((reductionChargeFields s extra).hessian.eval (.cons w (.cons (scalar σ) (.cons (vector y) .nil)))).get .here =
      FarFieldVort.hessianTensor (DefectFields.hessian (knotZeroHess F.params F.model σ y)) := by
  intro F
  let t := s.base.base.base
  let ref := InstanceData.Reduction.secantReferenceWitness s v
  let r := fieldWitness t ref
  have projected : read (packedReference s extra) w = ref.val := by
    rw [packedReference_eq, ← same]
    rfl
  change ((applyAt (packedReference s extra) [R0,Vec 3] (FarField.referenceHessian t)).eval
    (.cons w (.cons (scalar σ) (.cons (vector y) .nil)))).get .here = _
  rw [applyAt_eval, projected, referenceHessian_eval]
  have params := reference_shapeParams_zero t ref
  have model : (ProfileField.givenJets (ReferenceInstantiation.chart t) (ReferenceInstantiation.members t) r.val).model = F.model := rfl
  have h := ProfileField.givenHessianMap_eval (ReferenceInstantiation.chart t)
    (ReferenceInstantiation.members t) r (fun _ => 0) σ y (params.symm ▸ conj) (params.symm ▸ flip)
  rw [params, model] at h
  rw [h]
  rfl

/-- The zero Fourier coefficient uses the same knot-zero Hessian and is
evaluated at every plane point. -/
theorem reductionMean_eval (s : Layout n width c e m) (extra : ℕ) (w : Tensor (Data s extra))
    (v : (InstanceData.Reduction.certificate s).witness) (same : v.val = read (reductionInput s extra) w)
    (conj : let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
      FourierReference.ConjugateKeys F.params F.model)
    (flip : let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
      FourierReference.FlipKeys F.params F.model)
    (modes : let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
      FourierReference.ExactModes F.params F.model)
    (waves : let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
      FourierReference.HessianWaves F.params F.model)
    (p : ℝ × ℝ) :
    let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
    ((reductionChargeFields s extra).meanCoefficient.eval (planeInput w p)).get .here =
      fun x => labelGrad 19 (0,0) (vorticityGradOf (knotZeroHess F.params F.model)) p (x 0,x 1) := by
  intro F
  let t := s.base.base.base
  let ref := InstanceData.Reduction.secantReferenceWitness s v
  have projected : read (packedReference s extra) w = ref.val := by
    rw [packedReference_eq, ← same]
    rfl
  change ((applyAt (packedReference s extra) [R0,R0] (FarField.referenceMeanCoefficient t)).eval
    (.cons w (.cons (scalar p.1) (.cons (scalar p.2) .nil)))).get .here = _
  rw [applyAt_eval, projected]
  exact FarField.referenceMeanCoefficient_matches t ref p
    (ProfileField.representativeHessians (ReferenceInstantiation.chart t) (ReferenceInstantiation.members t)
      (fieldWitness t ref) (fun _ => 0)) conj flip modes waves

/-- The charge certificate uses the physical and mean Hessian of the same
reference as the cumulative paper decoder. -/
theorem reductionReferenceAgreement (s : Layout n width c e m) (extra : ℕ)
    (w : Tensor (Data s extra)) (v : (InstanceData.Reduction.certificate s).witness)
    (same : v.val = read (reductionInput s extra) w)
    (l : FiniteLayout (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift
      (InstanceData.Reduction.parameters s))
    (domain : Region (Data s extra) [Vec (InstanceData.Reduction.parameters s)])
    (coef : CoefficientFields (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift
      (InstanceData.Reduction.parameters s))
    (b : BasisFields (Data s extra) n)
    (reps : Finset (ℤ × ℤ))
    (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (InstanceData.Reduction.parameters s))
    (fourier : let ref := InstanceData.Reduction.secantReferenceWitness s v
      let F := ReferenceInstantiation.shape s.base.base.base ref.val
      FourierReference.ConjugateKeys F.params F.model ∧ FourierReference.FlipKeys F.params F.model ∧
        FourierReference.ExactModes F.params F.model ∧ FourierReference.HessianWaves F.params F.model) :
    ReferenceAgreement (reductionPrograms s extra l domain coef (reductionChargeFields s extra) b).charge w
      (InstanceData.Reduction.decodedData s (read (reductionInput s extra) w) reps D count B) := by
  let d := InstanceData.Reduction.decodedData s (read (reductionInput s extra) w) reps D count B
  let F := ReferenceInstantiation.shape s.base.base.base (InstanceData.Reduction.secantReferenceWitness s v).val
  have hess : d.givenHess = knotZeroHess F.params F.model := by
    unfold d F
    rw [← same]
    rfl
  have order : d.azimuthOrder = 19 := rfl
  obtain ⟨conj, flip, modes, waves⟩ := fourier
  refine ⟨?_, ?_, ?_⟩
  · change d.given = ShiftEnclosure.referenceAt (reductionChargeFields s extra).shift
      (read (reductionChargeFields s extra).reference w)
    exact (congrArg (ShiftEnclosure.referenceAt (reductionChargeFields s extra).shift)
      (referenceSlot_eq s extra w)).symm
  · intro K p hp σ θ
    rw [hess]
    exact reductionHessian_eval s extra w v same conj flip σ (cylPoint p.1 θ p.2)
  · intro K p hp
    rw [hess, order]
    exact reductionMean_eval s extra w v same conj flip modes waves p

/-- Project the same earlier reference from a witness of the full joint
certificate, and use its pointwise Hessian and mean in every resolved cell. -/
theorem reductionChargeBound_of_witness (s : Layout n width c e m) (extra : ℕ)
    (l : FiniteLayout (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift
      (InstanceData.Reduction.parameters s))
    (domain : Region (Data s extra) [Vec (InstanceData.Reduction.parameters s)])
    (coef : CoefficientFields (Data s extra) (InstanceData.Reduction.rowLayout s).rowShift
      (InstanceData.Reduction.parameters s))
    (b : BasisFields (Data s extra) n)
    (w : (certificate s extra (reductionPrograms s extra l domain coef (reductionChargeFields s extra) b)).witness)
    (reps : Finset (ℤ × ℤ)) (D : CellLayerData (InstanceData.Reduction.parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (InstanceData.Reduction.parameters s))
    (facts : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let D := (ProfileField.givenJets c rs v.val).model
        FourierReference.ConjugateKeys P D ∧ FourierReference.FlipKeys P D ∧
          FourierReference.ExactModes P D ∧ FourierReference.HessianWaves P D) :
    let base := reductionInput s extra
    let record := l.forReduction s base
    let d := InstanceData.Reduction.decodedData s (read base w.val) reps D count B
    let Q := record.withCharges w.val d (l.reductionMesh s base w.val reps D count B)
    ∀ K, IsChargeBound Q.azimuthOrder (Q.mesh.box K) (Q.mesh.resolved K)
      Q.given Q.givenHess (Q.charges (some K)) := by
  intro base record d Q
  let t := s.base.base.base
  let ref := InstanceData.Reduction.secantReferenceWitness s (reductionWitness w)
  have fourier := facts (ReferenceInstantiation.chart t) (ReferenceInstantiation.members t) (fieldWitness t ref)
  exact recordChargeBound record domain coef (reductionChargeFields s extra) b w.val (checked_of_witness w)
    d (l.reductionMesh s base w.val reps D count B)
    (reductionReferenceAgreement s extra w.val (reductionWitness w) (reductionWitness_val w)
      l domain coef b reps D count B fourier)

end
end AlpogeBuckmaster.Translation.CellReduction
