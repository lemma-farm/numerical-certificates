import Translation.WeightEnclosureReductionSamples
import Translation.ReferenceFarField
import Translation.FourierReferenceSecantMap
import Translation.ProfileHessianMembers

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates
open private referenceInput_eval from Translation.ReferenceInstantiationData

private theorem profilePrefix_eval (s : InstantiationCandidate.Layout n)
    (w : Tensor (ReferenceInstantiation.Data s)) :
    (ReferenceInstantiation.referenceInput s).eval (.cons w .nil) =
      .cons (ReferenceInstantiation.referenceData s w) .nil :=
  referenceInput_eval s w

end AlpogeBuckmaster.Translation.WeightEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell Breakdown.CertCell.GivenShape
open Breakdown.CellLayerSystem InstanceData FourierReference DefectFields
open TensorMap (pairMaps_eval pipeMaps_eval)
open private fieldWitness from Translation.FourierReferenceCandidate
open private reference_shapeParams_zero referenceHessian_eval from Translation.ReferenceFarField
open private flattenIncrement_eval from Translation.FourierReferenceSecantMap
open private vortGradMap_coord from Translation.FarFieldVort
open private one from Translation.AppendBlock
noncomputable section

def HessianFacts (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) : Prop :=
  let t := s.base.base.base
  let F := ReferenceInstantiation.shape t (referenceWitness s w).val
  ConjugateKeys F.params F.model ∧ FlipKeys F.params F.model ∧ ExactModes F.params F.model

theorem hessianFacts_of_reference
    (modes : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        ExactModes (ProfileField.shapeParams c rs v.val) (ProfileField.givenJets c rs v.val).model)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        VelocityFormula P J ∧ ConjugateKeys P J ∧ FlipKeys P J)
    (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) :
    HessianFacts s w := by
  let t := s.base.base.base
  let r := fieldWitness t (referenceWitness s w)
  have f := velocity (ReferenceInstantiation.chart t) (ReferenceInstantiation.members t) r
  exact ⟨f.2.1,f.2.2,modes _ _ r⟩

set_option maxHeartbeats 850000 in
theorem modalVorticityGradientAmplitude_eval (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness)
    (facts : HessianFacts s w) (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s)) (β : Label)
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let actual := Reduction.decodedData s w.val reps D count B
    let raw := Reduction.weightData s w.val
    (modalVorticityGradientAmplitude s β).eval (query s w.val seed ε σ y d ι) =
      amplitudeArguments (flattenGrad (curlGradOfSecondDeriv (modeSecondDeriv β actual.givenHess σ y)))
        ((decodeAmplitude s.weights.bounds raw HarmonicLayout.vorticityGradient β).eval
          (decodeWeights s.weights.weights raw).chart y) ε := by
  intro actual raw
  let t := s.base.base.base
  let chart := ReferenceInstantiation.chart t
  let rs := ReferenceInstantiation.members t
  let v := referenceWitness s w
  let r := fieldWitness t v
  let F := ReferenceInstantiation.shape t v.val
  let pzero := reference_shapeParams_zero t v
  have replay := ProfileField.hessianModeMap_eval_of_reps chart rs r (fun _ => 0) β σ y
    (ProfileField.representativeHessians chart rs r (fun _ => 0))
    (pzero.symm ▸ facts.1) (pzero.symm ▸ facts.2.1) (pzero.symm ▸ facts.2.2)
  rw [pzero] at replay
  have eq : actual.givenHess = knotZeroHess F.params F.model := rfl
  have mode :
      (modalHessianQuery s β).eval (query s w.val seed ε σ y d ι) =
        .cons (FarFieldVort.modeTensor (modeSecondDeriv β actual.givenHess σ y)) .nil := by
    simp only [modalHessianQuery,pipeMaps_eval,pairMaps_eval]
    change (ProfileField.hessianModeMap chart rs β).eval
      (((ReferenceInstantiation.referenceInput t).eval ((Cumulative.referenceInput s).eval (.cons w.val .nil))).append
        (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (vector y) .nil)))) = _
    rw [Cumulative.referenceInput_eval]
    change (ProfileField.hessianModeMap chart rs β).eval
      (((ReferenceInstantiation.referenceInput t).eval (.cons v.val .nil)).append
        (.cons (fun _ => 0) (.cons (fun _ => σ) (.cons (vector y) .nil)))) = _
    rw [profilePrefix_eval t v.val, eq]
    exact replay
  simp only [modalVorticityGradientAmplitude,pipeMaps_eval,pairMaps_eval,mode,
    harmonicBound_eval,FarFieldVort.curlMode_eval,flattenIncrement_eval]
  rfl

private theorem matrixActionComplex_eval (H : Space →L[ℝ] Space →L[ℝ] Space) (d : Space) :
    matrixActionComplex.eval ((FarFieldVort.vortGradient.eval
      (.cons (FarFieldVort.hessianTensor (hessian H)) .nil)).append
        (.cons (vector d) .nil : Tuple Tensor [Vec 3])) =
      .cons (fun o => complexSpace (CoerciveWeak.vortGradMap H d) (o 0)) .nil := by
  let G := (FarFieldVort.vortGradient.eval (.cons (FarFieldVort.hessianTensor (hessian H)) .nil)).get .here
  rw [one (FarFieldVort.vortGradient.eval _)]
  apply congrArg (fun g : Tensor (CVec 3) => Tuple.cons g .nil)
  funext o
  change (∑ p : Coord [3,3], ∑ v : Coord [3],
    ((G p * d (v 0) : ℝ) : ℂ) * PlaneJoins.gate (k := .complex) (o 0).val (p 0).val *
      PlaneJoins.gate (k := .complex) (p 1).val (v 0).val) = _
  rw [sumMatrix]
  simp only [sumVector]
  change (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    ((G (pairCoord i j) * d k : ℝ) : ℂ) * PlaneJoins.gate (k := .complex) (o 0).val i.val *
      PlaneJoins.gate (k := .complex) j.val k.val) = _
  have pick (i : Fin 3) (f : Fin 3 → ℂ) :
      (∑ j, f j * PlaneJoins.gate (k := .complex) i.val j.val) = f i := by
    have eq (j : Fin 3) : i.val = j.val ↔ i = j := Fin.ext_iff.symm
    simp [PlaneJoins.gate_complex,mul_ite,eq]
  simp only [pick,← Finset.sum_mul]
  simp only [G,FarFieldVort.vortGradient_eval,← Complex.ofReal_sum,complexSpace]
  congr 1
  rw [vortGradMap_coord]
  apply Finset.sum_congr rfl
  intro i _
  rw [show CoerciveWeak.vortGradMap H (unitVector i) (o 0) = vortGrad H (o 0) i by
    rw [vortGradMap_coord]
    simp [unitVector,PiLp.single_apply,mul_ite]]

private theorem scaledChartBound_eval (b : ℝ) (d : Space) :
    scaledChartBound.eval (.cons (fun _ => b) (.cons (vector d) .nil)) =
      .cons (fun _ => b * ‖d‖) .nil := by
  let x : Tuple Tensor [Vec 3] := .cons (vector d) .nil
  change Tuple.cons (F := Tensor) (a := R0) (fun _ => ∑ o : Coord [], ∑ _ : Coord [],
    b * Real.sqrt ((ShiftEnclosure.normSq .here).eval x o)) .nil = _
  have read (o : Coord []) : (ShiftEnclosure.normSq .here).eval x o = ‖d‖ ^ 2 :=
    ShiftEnclosure.normSq_eval _ _ d (fun _ => rfl) o
  simp [read,Coord,Real.sqrt_sq (norm_nonneg _)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1300000 in
theorem physicalVorticityGradientAmplitude_eval (s : Reduction.Layout n width c e m)
    (w : (Reduction.certificate s).witness) (facts : HessianFacts s w)
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m)
    (count : D.mesh.count = n) (B : ReductionEntries (Parameters s))
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let actual := Reduction.decodedData s w.val reps D count B
    let raw := Reduction.weightData s w.val
    (physicalVorticityGradientAmplitude s).eval (query s w.val seed ε σ y d ι) =
      amplitudeArguments (complexSpace (CoerciveWeak.vortGradMap (actual.givenHess σ y) d))
        ((decodeChartBound s.weights.bounds.supVorticityGradient raw).eval
          (decodeWeights s.weights.weights raw).chart y * ‖d‖) ε := by
  intro actual raw
  let t := s.base.base.base
  let chart := ReferenceInstantiation.chart t
  let rs := ReferenceInstantiation.members t
  let v := referenceWitness s w
  let r := fieldWitness t v
  let H := actual.givenHess σ y
  let F := ReferenceInstantiation.shape t v.val
  let pzero := reference_shapeParams_zero t v
  have replay := ProfileField.givenHessianMap_eval_of_reps chart rs r (fun _ => 0) σ y
    (ProfileField.representativeHessians chart rs r (fun _ => 0))
    (pzero.symm ▸ facts.1) (pzero.symm ▸ facts.2.1)
  rw [pzero] at replay
  have hessianRead :
      (FarField.referenceHessian t).eval (.cons v.val (.cons (fun _ => σ) (.cons (vector y) .nil))) =
        .cons (FarFieldVort.hessianTensor (hessian H)) .nil := by
    have read : (FarField.referenceHessian t).eval
        (.cons v.val (.cons (fun _ => σ) (.cons (vector y) .nil))) =
        (ProfileField.givenHessianMap chart rs).eval (ProfileField.hessianInputs chart rs r.val (fun _ => 0) σ y) :=
      referenceHessian_eval t v σ y
    have eq : H = knotZeroHess F.params F.model σ y := rfl
    rw [read, replay, eq]
    rfl
  let env := query s w.val seed ε σ y d ι
  let G := (((dataQuery s).pipeMaps (referenceInput s)).pairMaps (timePoint s)).pipeMaps
    (FarField.referenceHessian t)
  let limit := (weightPoint s).pipeMaps
    (chartBoundInput s.weights.weights.length s.weights.bounds.supVorticityGradient)
  have g : G.eval env = .cons (FarFieldVort.hessianTensor (hessian H)) .nil := by
    simp only [G,pipeMaps_eval,pairMaps_eval]
    change (FarField.referenceHessian t).eval
      (((referenceInput s).eval (.cons w.val .nil)).append
        (.cons (fun _ => σ) (.cons (vector y) .nil) : Tuple Tensor [R0,Vec 3])) = _
    rw [Cumulative.referenceInput_eval s w.val]
    exact hessianRead
  have dval : (directionQuery s).eval env = .cons (vector d) .nil := rfl
  have slack : (slackQuery s).eval env = .cons (fun _ => ε) .nil := rfl
  let action := ((G.pipeMaps FarFieldVort.vortGradient).pairMaps (directionQuery s)).pipeMaps matrixActionComplex
  let allowance := (limit.pairMaps (directionQuery s)).pipeMaps scaledChartBound
  have sample : action.eval env = .cons (fun o => complexSpace (CoerciveWeak.vortGradMap H d) (o 0)) .nil := by
    simp only [action,pipeMaps_eval,pairMaps_eval,dval]
    rw [g]
    exact matrixActionComplex_eval H d
  let cap := (decodeChartBound s.weights.bounds.supVorticityGradient raw).eval
    (decodeWeights s.weights.weights raw).chart y
  have b : limit.eval env = .cons (fun _ => cap) .nil :=
    boundQuery_eval s w.val s.weights.bounds.supVorticityGradient seed ε σ y d ι
  have full : allowance.eval env = .cons (fun _ => cap * ‖d‖) .nil := by
    simp only [allowance,pipeMaps_eval,pairMaps_eval,dval]
    rw [b]
    exact scaledChartBound_eval cap d
  change (action.pairMaps (allowance.pairMaps (slackQuery s))).eval env = _
  rw [pairMaps_eval, pairMaps_eval, sample, full, slack]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
