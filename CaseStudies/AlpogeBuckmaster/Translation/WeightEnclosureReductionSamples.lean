import Translation.WeightEnclosureReductionPrograms

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem InstanceData ScalarShape
open TensorMap (pairMaps_eval pipeMaps_eval)
open private one from Translation.AppendBlock
noncomputable section

def referenceWitness (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) :
    (ReferenceInstantiation.certificate s.base.base.base).witness :=
  let root := Reduction.rootWitness s w
  let p := FrozenEnclosureCandidate.potentialWitness s.base.base (ReductionAdjoint.baseWitness s.base root)
  AppendBlock.baseWitness (ReferenceInstantiation.certificate s.base.base.base)
    (AdjointLinks.coefficientBlock (Parameters s)) (LinkedPotentials.baseWitness s.base.base p)

def shiftWitness (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) :
    (ShiftEnclosure.certificate (shiftLayout s)).witness :=
  let t := Reduction.rowLayout s
  let cell := ReductionScalars.cellWitness s.base (Reduction.rootWitness s w)
  let box := ShapeCandidate.baseWitness t (CellConstants.shapeWitness t cell)
  RowShift.shiftWitness t.rowShift (RowActuators.rowShiftWitness t box)

theorem shiftWitness_data (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness) :
    (shiftWitness s w).val = shiftData s w.val := by
  let t := Reduction.rowLayout s
  let cell := ReductionScalars.cellWitness s.base (Reduction.rootWitness s w)
  change RowActuators.shiftTable t (ShapeCandidate.baseData t cell.val) = _
  rw [ReductionScalars.cellWitness_value]
  rfl

theorem period_from_shape (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) :
    (Reduction.decodedData s w reps D count B).cert.period = ShapeValues.periodAt (shiftLayout s) (shapeData s w) := by
  let a := s.base.base.base
  let r := ReductionAdjoint.reductionData s.base (Reduction.root s w)
  funext q
  exact AdjointLinks.period_withAffine (shiftLayout s) (LinkedInstantiation.freqTable a (ReductionCandidate.core a r))
    (ReductionCandidate.links a r) B.offset D q

theorem given_from_shift (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) :
    (Reduction.decodedData s w reps D count B).given = ShiftEnclosure.referenceAt (shiftLayout s) (shiftData s w) :=
  rfl

theorem exists_seed (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness)
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (q : Fin (Parameters s) → ℝ)
    (hq : q ∈ (Reduction.decodedData s w.val reps D count B).cert.params) :
    ∃ seed, enclosureParameter (shiftLayout s) (shiftData s w.val) seed = q := by
  let t := shiftLayout s
  let raw := shiftData s w.val
  let v := shiftWitness s w
  have domain : q ∈ Parameters.domain (ShiftEnclosure.adjoints t)
      (fun i => ShiftEnclosure.packedEntry raw (ShiftEnclosure.offRadius t) i.val)
      (fun i => ShiftEnclosure.packedEntry raw (ShiftEnclosure.offScale t) i.val)
      (ShiftEnclosure.packedEntry raw 0 ScalarField.stiffRadius.column) := hq
  have value : v.val = raw := shiftWitness_data s w
  have range := ShiftEnclosure.range_projectSeed t v
  rw [value] at range
  rw [← range] at domain
  obtain ⟨z,hz⟩ := domain
  exact ⟨fun o => z (o 0),hz⟩

theorem boundQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (b : ChartBoundLayout width) (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    ((weightPoint s).pipeMaps (chartBoundInput s.weights.weights.length b)).eval (query s w seed ε σ y d ι) =
      .cons (fun _ => (decodeChartBound b (Reduction.weightData s w)).eval
        (decodeWeights s.weights.weights (Reduction.weightData s w)).chart y) .nil := by
  simp only [weightPoint,pairMaps_eval,pipeMaps_eval]
  change (chartBoundInput s.weights.weights.length b).eval
    (((weightInput s).eval (.cons w .nil)).append (.cons (vector y) .nil : Tuple Tensor [Vec 3])) = _
  rw [weightInput_eval]
  exact chartBoundInput_eval _ _ _ _ _ rfl

theorem harmonicBound_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (select : HarmonicLayout width → ChartBoundLayout width) (β : Label) (seed : Tensor (Vec (Parameters s)))
    (ε σ : ℝ) (y d : Space) (ι : Label) :
    (harmonicBound s select β).eval (query s w seed ε σ y d ι) =
      .cons (fun _ => (decodeAmplitude s.weights.bounds (Reduction.weightData s w) select β).eval
        (decodeWeights s.weights.weights (Reduction.weightData s w)).chart y) .nil := by
  cases found : s.weights.bounds.harmonics.find? (fun h => h.label == β) with
  | some h =>
    simp only [harmonicBound,decodeAmplitude,found,Option.map_some,Option.getD_some]
    exact boundQuery_eval s w (select h) seed ε σ y d ι
  | none =>
    have zero (P : CellCert.GivenFields.ChartParams) : zeroBound.eval P y = 0 := by
      by_cases h : y = 0 <;>
        simp [zeroBound,ChartBound.eval,h,planeMinEval,Breakdown.CertCell.Instance.StepDatum.upperValue,
          Breakdown.CertCell.Instance.StepDatum.lowerValue]
    simp only [harmonicBound,decodeAmplitude,found,Option.map_none,Option.getD_none,zero]
    rfl

theorem velocityAmplitude_eval
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        FourierReference.VelocityFormula P J ∧ FourierReference.ConjugateKeys P J ∧ FourierReference.FlipKeys P J)
    (s : Reduction.Layout n width c e m) (w : (Reduction.certificate s).witness)
    (reps : Finset Label) (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (β : Label) (seed : Tensor (Vec (Parameters s)))
    (ε σ : ℝ) (y d : Space) (ι : Label) :
    let actual := Reduction.decodedData s w.val reps D count B
    let raw := Reduction.weightData s w.val
    (velocityAmplitude s β).eval (query s w.val seed ε σ y d ι) =
      amplitudeArguments (modeVel β actual.given σ y)
        ((decodeAmplitude s.weights.bounds raw HarmonicLayout.velocity β).eval (decodeWeights s.weights.weights raw).chart y) ε := by
  intro actual raw
  simp only [velocityAmplitude,pipeMaps_eval,pairMaps_eval,harmonicBound_eval]
  let r := referenceWitness s w
  let E := r.val
  let t := s.base.base.base
  let f := FourierReference.referenceVelocityMap t β
  let x : Tuple Tensor [ReferenceInstantiation.Data t,R0,Vec 3] :=
    .cons E (.cons (fun _ => σ) (.cons (vector y) .nil))
  have ref : (referenceInput s).eval (.cons w.val .nil) = .cons E .nil := referenceInput_eval s w.val
  have a : f.eval x = .cons (fun o => modeVel β actual.given σ y (o 0)) .nil := by
    rw [one (f.eval x)]
    apply congrArg (fun g : Tensor (CVec 3) => Tuple.cons g .nil)
    funext o
    have eta : o = vecCoord (o 0) := by funext j; exact Fin.cases rfl (fun k => Fin.elim0 k) j
    rw [eta]
    exact FourierReference.referenceVelocityMap_modeVel agree velocity t r reps D count β σ y (o 0)
  change (f.eval (((referenceInput s).eval (.cons w.val .nil)).append
    (.cons (fun _ => σ) (.cons (vector y) .nil) : Tuple Tensor [R0,Vec 3]))).append _ = _
  rw [ref]
  change (f.eval x).append _ = _
  rw [a]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
