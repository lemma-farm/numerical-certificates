import Translation.WeightEnclosureReductionHessian
import Translation.WeightEnclosureReductionMajorants

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem InstanceData
open private cnormSq_flattenGrad norm_complexSpace from Translation.WeightEnclosureAdmissible
noncomputable section

/-- First derivatives are supplied by independent finite-secant checks.
Their bounds refer to the same decoded field and chart tables. -/
structure FirstDerivativeBounds (d : CellLayerData k C e m) : Prop where
  grad : ∀ q β, β ∈ (d.bounds q).harmonics → ∀ σ y,
    Coercive.gradAmp (gradField d.given) β σ y ≤ (d.bounds q).ampGradW β y
  vort : ∀ q β, β ∈ (d.bounds q).harmonics → ∀ σ y,
    Coercive.vortAmp (gradField d.given) β σ y ≤ (d.bounds q).ampVort β y
  supVort : ∀ q σ y, ‖curlVec (fderiv ℝ (d.given σ) y)‖ ≤ (d.bounds q).supVort y

set_option maxHeartbeats 1450000 in
theorem presentsEnclosure_of_sharedPrograms
    (agree : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness), ProfileField.AgreesWithPaper c rs v.val)
    (velocity : ∀ (c : ProfileField.Chart) (rs : List ProfileField.Member)
      (v : (ProfileField.certificate c rs).witness),
        let P := ProfileField.shapeParams c rs v.val
        let J := (ProfileField.givenJets c rs v.val).model
        FourierReference.VelocityFormula P J ∧ FourierReference.ConjugateKeys P J ∧ FourierReference.FlipKeys P J)
    (s : Reduction.Layout n width c e m) (reps : Finset Label)
    (w : (certificate s (sharedPrograms s) reps).witness)
    (D : CellLayerData (Parameters s) (Fin c) e m) (count : D.mesh.count = n)
    (B : ReductionEntries (Parameters s)) (N : CoerciveNumbers)
    (hess : HessianFacts s (baseWitness s (sharedPrograms s) w))
    (first : FirstDerivativeBounds (Reduction.decodedData s w.val reps D count B)) :
    PresentsEnclosure (sharedPrograms s) w.val (Reduction.decodedData s w.val reps D count B)
      (ReductionAdjoint.numbers s.base (Reduction.root s w.val) N) := by
  let w₀ := baseWitness s (sharedPrograms s) w
  let out := Reduction.decodedData s w.val reps D count B
  let numbers := ReductionAdjoint.numbers s.base (Reduction.root s w.val) N
  let raw := Reduction.weightData s w.val
  let W := decodeWeights s.weights.weights raw
  let X := Reduction.paperInstance s w.val
  let h := (decodeBoundValues s.weights.bounds raw W.chart).bounds
  let epsSpeed (j : Fin e) := (decodeChartBound (s.weights.bounds.epsSpeed j) raw).eval W.chart
  let muSpeed (j : Fin m) := (decodeChartBound (s.weights.bounds.muSpeed j) raw).eval W.chart
  let weight (q : Fin (Parameters s) → ℝ) := W.pieces (X.epsFrame q) (X.muFrame q) epsSpeed muSpeed
  have retain := weightBoundsRetained s (sharedPrograms s) reps w D count B
  have weights (q : Fin (Parameters s) → ℝ) : out.pieces q = weight q :=
    (congrArg (fun a : CellLayerData (Parameters s) (Fin c) e m => a.pieces q) retain).symm
  have bounds (q : Fin (Parameters s) → ℝ) : out.bounds q = h :=
    (congrArg (fun a : CellLayerData (Parameters s) (Fin c) e m => a.bounds q) retain).symm
  let P := ShapeValues.periodAt (shiftLayout s) (shapeData s w.val)
  have period : out.cert.period = P := period_from_shape s w.val reps D count B
  have given : out.given = ShiftEnclosure.referenceAt (shiftLayout s) (shiftData s w.val) :=
    given_from_shift s w.val reps D count B
  have valid : Breakdown.CertCell.Instance.IsWeightValues W := validWeights s w₀
  change PresentsEnclosure (sharedPrograms s) w.val out numbers
  intro q hq
  obtain ⟨seed,seedRead⟩ := exists_seed s w₀ reps D count B q hq
  have eq : enclosureParameter (shiftLayout s) (shiftData s w.val) seed = q := seedRead
  refine ⟨seed,fun ε σ y d ι => ?_⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro β _
    rw [bounds q]
    exact velocityAmplitude_eval agree velocity s w₀ reps D count B β seed ε σ y d ι
  · intro β hb
    apply Or.inr
    simpa only [cnormSq_flattenGrad,Coercive.gradAmp] using first.grad q β hb σ y
  · intro β hb
    exact Or.inr (first.vort q β hb σ y)
  · intro β _
    rw [bounds q]
    exact modalVorticityGradientAmplitude_eval s w₀ hess reps D count B β seed ε σ y d ι
  · apply Or.inr
    rw [norm_complexSpace]
    exact first.supVort q σ y
  · rw [bounds q]
    exact physicalVorticityGradientAmplitude_eval s w₀ hess reps D count B seed ε σ y d ι
  · intro j
    rw [weights q,given]
    have read := speedQuery_eval s w.val s.weights.epsFrame j (s.weights.bounds.epsSpeed j) seed ε σ y d ι
    dsimp only at read
    rw [eq] at read
    exact read
  · intro j
    rw [weights q,given]
    have read := speedQuery_eval s w.val s.weights.muFrame j (s.weights.bounds.muSpeed j) seed ε σ y d ι
    dsimp only at read
    rw [eq] at read
    exact read
  · intro j
    rw [weights q,period]
    change ((periodQuery s).pairMaps (frameQuery s s.weights.epsFrame j)).eval
      (query s w.val seed ε σ y d ι) = _
    rw [TensorMap.pairMaps_eval,periodQuery_eval,frameQuery_eval,eq]
    rfl
  · intro j
    rw [weights q,period]
    change ((periodQuery s).pairMaps (frameQuery s s.weights.muFrame j)).eval
      (query s w.val seed ε σ y d ι) = _
    rw [TensorMap.pairMaps_eval,periodQuery_eval,frameQuery_eval,eq]
    rfl
  · rw [weights q,period]
    have read := muRatioQuery_eval s w.val seed ε σ y d ι
    dsimp only at read
    rw [eq] at read
    exact read
  · rw [weights q]
    exact epsSumQuery_eval s w.val seed ε σ y d ι
  · rw [weights q]
    exact epsGradSumQuery_read s w.val valid (X.epsFrame q) (X.muFrame q) epsSpeed muSpeed seed ε σ y d ι
  · change SumMajorizes ((convectionQuery s).eval (query s w.val seed ε σ y d ι))
      ![(out.pieces q).convD ((out.pieces q).classOf ι) y,(out.pieces q).shareHat (out.bounds q) ι y] 1 ε
    rw [weights q,bounds q]
    exact convectionQuery_read s w.val valid (X.epsFrame q) (X.muFrame q) epsSpeed muSpeed seed ε σ y d ι


end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
