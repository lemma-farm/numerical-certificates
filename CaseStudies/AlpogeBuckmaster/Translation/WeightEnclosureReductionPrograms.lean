import Certificate.WeightEnclosureReductionPrograms
import Translation.WeightEnclosureReduction
import Translation.WeightEnclosureScalarEvaluation
import Translation.WeightEnclosureChart
import Translation.WeightEnclosureFrames
import Translation.FourierReferenceCandidate
import Translation.InstanceScalars

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode Breakdown Breakdown.CertCell
open Breakdown.CertCell.GivenShape Breakdown.CellLayerSystem InstanceData
open TensorMap (pairMaps_eval pipeMaps_eval)
open private one from Translation.AppendBlock
open private shiftInput_eval from Translation.CellConstants
open private inverseScalar_eval from Translation.WeightEnclosureFrames
noncomputable section

abbrev QueryEnvironment (s : Reduction.Layout n width c e m) := Tuple Tensor (Inputs s)

def query (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) : QueryEnvironment s :=
  .cons w (enclosureTests seed ε σ y d ι)

theorem referenceInput_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s)) :
    (referenceInput s).eval (.cons w .nil) = .cons (ReductionView.referenceData s.base s.model w) .nil := by
  simp only [referenceInput, Reduction.potentialInput, pipeMaps_eval]
  rfl

abbrev shapeData (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s)) :=
  ShapeCandidate.shapeData (Reduction.rowLayout s) (ReductionScalars.baseShape s.base (Reduction.root s w))

abbrev shiftData (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s)) :=
  RowActuators.shiftTable (Reduction.rowLayout s)
    (ShapeCandidate.baseData (Reduction.rowLayout s) (ReductionScalars.baseShape s.base (Reduction.root s w)))

theorem packedShape_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s)) :
    (packedShape s).eval (.cons w .nil) = .cons (shapeData s w) .nil := by
  rw [packedShape, pipeMaps_eval, InstanceScalars.shapeInput_eval]
  exact one _

theorem packedShift_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s)) :
    (packedShift s).eval (.cons w .nil) = .cons (shiftData s w) .nil := by
  rw [packedShift, pipeMaps_eval, InstanceScalars.shapeInput_eval, shiftInput_eval]

theorem projectedParameter_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    (projectedParameter s).eval (query s w seed ε σ y d ι) =
      .cons (fun o => enclosureParameter (shiftLayout s) (shiftData s w) seed (o 0)) .nil := by
  simp only [projectedParameter, pipeMaps_eval, pairMaps_eval]
  change (ShiftEnclosure.projectSeed (shiftLayout s)).eval
    (((packedShift s).eval (.cons w .nil)).append (.cons seed .nil : Tuple Tensor [Vec (Parameters s)])) = _
  rw [packedShift_eval]
  let out := (ShiftEnclosure.projectSeed (shiftLayout s)).eval (.cons (shiftData s w) (.cons seed .nil))
  change out = _
  rw [one out]
  congr 1

theorem frameQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (f : FrameLayout width (Parameters s) p) (i : Fin p)
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    (frameQuery s f i).eval (query s w seed ε σ y d ι) =
      .cons (fun _ => frameAt f (Reduction.weightData s w)
        (enclosureParameter (shiftLayout s) (shiftData s w) seed) i) .nil := by
  simp only [frameQuery, pipeMaps_eval, pairMaps_eval]
  change (affineFrame f i).eval (((weightInput s).eval (.cons w .nil)).append
    ((projectedParameter s).eval (query s w seed ε σ y d ι))) = _
  rw [weightInput_eval, projectedParameter_eval]
  exact affineFrame_eval f i _ _

theorem periodQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    (periodQuery s).eval (query s w seed ε σ y d ι) =
      .cons (fun _ => ShapeValues.periodAt (shiftLayout s) (shapeData s w)
        (enclosureParameter (shiftLayout s) (shiftData s w) seed)) .nil := by
  simp only [periodQuery, pipeMaps_eval, pairMaps_eval]
  change inverseScalar.eval ((ShapeValues.frequency (shiftLayout s)).eval
    (((packedShape s).eval (.cons w .nil)).append
      ((projectedParameter s).eval (query s w seed ε σ y d ι)))) = _
  rw [packedShape_eval, projectedParameter_eval]
  rw [one ((ShapeValues.frequency (shiftLayout s)).eval _), inverseScalar_eval]
  congr 2

theorem scalarQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (f : ScalarField) (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    (scalarQuery s f).eval (query s w seed ε σ y d ι) =
      .cons (fun _ => ShiftEnclosure.packedEntry (shiftData s w) 0 f.column) .nil := by
  simp only [scalarQuery, pipeMaps_eval]
  have block : (dataQuery s).eval (query s w seed ε σ y d ι) = .cons w .nil := rfl
  rw [block,packedShift_eval]
  refine congrArg (fun a : Tensor R0 => Tuple.cons a .nil) (funext fun o => ?_)
  exact ShiftEnclosure.readAt_eval .here _ _ o

theorem weightSample_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (b : ScalarBlock width) (decay : ℕ) (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    (weightSample s b decay).eval (query s w seed ε σ y d ι) =
      .cons (fun _ => (decodeScalar b decay (Reduction.weightData s w)).eval
        (decodeWeights s.weights.weights (Reduction.weightData s w)).chart y) .nil := by
  simp only [weightSample, weightPoint, pipeMaps_eval, pairMaps_eval]
  change (chartScalarInput s.weights.weights.length b decay).eval
    (((weightInput s).eval (.cons w .nil)).append (.cons (vector y) .nil : Tuple Tensor [Vec 3])) = _
  rw [weightInput_eval]
  exact chartScalarInput_eval _ _ _ _ _ _ rfl

theorem speedQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (f : FrameLayout width (Parameters s) p) (i : Fin p) (b : ChartBoundLayout width)
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    let raw := Reduction.weightData s w
    (speedQuery s f i b).eval (query s w seed ε σ y d ι) =
      speedArgs (ShiftEnclosure.referenceAt (shiftLayout s) (shiftData s w) σ y) y
        (frameAt f raw q i) ((decodeChartBound b raw).eval (decodeWeights s.weights.weights raw).chart y) ε := by
  intro q raw
  unfold speedQuery
  refine referenceSpeedInputs_eval (shiftLayout s) s.weights.weights.length b _ _ _ _ _ _ _ _ _ ?_ rfl
  simp only [pairMaps_eval,pipeMaps_eval,frameQuery_eval]
  have data : (dataQuery s).eval (query s w seed ε σ y d ι) = .cons w .nil := rfl
  rw [data,packedShift_eval,weightInput_eval]
  rfl


private theorem consScalar_eval (a : ℝ) (v : Fin n → ℝ) :
    (consScalar n).eval (.cons (fun _ => a) (.cons (fun o => v (o 0)) .nil)) =
      .cons (fun o => Fin.cases a v (o 0)) .nil := by
  let head (i : Fin (n+1)) :=
    ∑ _ : Coord [], PlaneJoins.gate (k := .real) i.val (0 : Fin (n+1)).val * a
  let tail (i : Fin (n+1)) :=
    ∑ j : Coord [n], PlaneJoins.gate (k := .real) i.val (j 0).succ.val * v (j 0)
  have head_eq (i : Fin (n+1)) : head i = if i = 0 then a else 0 := by
    unfold head
    simp_rw [PlaneJoins.gate_real_fin i (0 : Fin (n+1))]
    split <;> simp [Coord]
  have tail_eq (i : Fin (n+1)) : tail i = Fin.cases 0 v i := by
    unfold tail
    rw [sumVector]
    change (∑ j : Fin n, PlaneJoins.gate (k := .real) i.val j.succ.val * v j) = _
    simp only [PlaneJoins.gate_real_fin]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [fun j : Fin n => Ne.symm (Fin.succ_ne_zero j)]
    · simp [ite_mul]
  have total (i : Fin (n+1)) : head i + tail i = Fin.cases a v i := by
    rw [head_eq,tail_eq]
    refine Fin.cases ?_ (fun l => ?_) i
    · simp
    · simp [Fin.succ_ne_zero]
  apply congrArg (fun f : Tensor (Vec (n+1)) => Tuple.cons f .nil)
  funext o
  change (∑ i : Coord [n+1], ∑ j : Coord [n+1], (head (i 0)+tail (j 0)) *
    PlaneJoins.gate (k := .real) (o 0).val (i 0).val *
    PlaneJoins.gate (k := .real) (o 0).val (j 0).val) = _
  rw [sumVector]
  simp only [sumVector]
  change (∑ i : Fin (n+1), ∑ j : Fin (n+1), (head i + tail j) *
    PlaneJoins.gate (k := .real) (o 0).val i.val *
    PlaneJoins.gate (k := .real) (o 0).val j.val) = _
  let k : Fin (n+1) := o 0
  have pick (funVal : Fin (n+1) → ℝ) :
      (∑ j, funVal j * PlaneJoins.gate (k := .real) k.val j.val) = funVal k := by
    simp [PlaneJoins.gate_real_fin,mul_ite]
  have inner (i : Fin (n+1)) :
      (∑ j, (head i+tail j) * PlaneJoins.gate (k := .real) k.val i.val *
        PlaneJoins.gate (k := .real) k.val j.val) =
        (head i + tail k)*PlaneJoins.gate (k := .real) k.val i.val := pick _
  change (∑ i : Fin (n+1), ∑ j : Fin (n+1), (head i + tail j) *
    PlaneJoins.gate (k := .real) k.val i.val * PlaneJoins.gate (k := .real) k.val j.val) = _
  simp only [inner]
  rw [pick]
  exact total k

theorem scalarVector_eval (n : ℕ) (program : Fin n → TensorMap Γ [R0])
    (env : Tuple Tensor Γ) (a : Fin n → ℝ)
    (reads : ∀ i, (program i).eval env = .cons (fun _ => a i) .nil) :
    (scalarVector n program).eval env = .cons (fun o => a (o 0)) .nil := by
  induction n with
  | zero =>
    change Tuple.cons _ .nil = _
    exact congrArg (fun f : Tensor (Vec 0) => Tuple.cons f .nil) (funext fun o => Fin.elim0 (o 0))
  | succ n ih =>
    simp only [scalarVector,pipeMaps_eval,pairMaps_eval,reads,ih _ _ (fun i => reads i.succ)]
    change (consScalar n).eval (.cons (fun _ => a 0) (.cons (fun o => a (o 0).succ) .nil)) = _
    refine (consScalar_eval (n := n) (a 0) (fun i => a i.succ)).trans ?_
    congr 1
    funext o
    exact Fin.cases rfl (fun _ => rfl) (o 0)


theorem muRatioQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let raw := Reduction.weightData s w
    let W := decodeWeights s.weights.weights raw
    let q := enclosureParameter (shiftLayout s) (shiftData s w) seed
    (muRatioQuery s).eval (query s w seed ε σ y d ι) =
      ratioArguments (fun j => (W.mu j).weight.eval W.chart y) (frameAt s.weights.muFrame raw q)
        (ShapeValues.periodAt (shiftLayout s) (shapeData s w) q)
        (ShiftEnclosure.packedEntry (shiftData s w) 0 ScalarField.ratio.column) ε := by
  intro raw W q
  have weight (j : Fin m) := weightSample_eval s w (s.weights.weights.mu j).weight 2 seed ε σ y d ι
  have frame (j : Fin m) := frameQuery_eval s w s.weights.muFrame j seed ε σ y d ι
  simp only [muRatioQuery,pairMaps_eval,scalarVector_eval _ _ _ _ weight,
    scalarVector_eval _ _ _ _ frame,periodQuery_eval,scalarQuery_eval]
  rfl

theorem epsSumQuery_eval (s : Reduction.Layout n width c e m) (w : Tensor (Reduction.Data s))
    (seed : Tensor (Vec (Parameters s))) (ε σ : ℝ) (y d : Space) (ι : Label) :
    let W := decodeWeights s.weights.weights (Reduction.weightData s w)
    (epsSumQuery s).eval (query s w seed ε σ y d ι) =
      sumArguments (fun j => (W.eps j).weight.eval W.chart y)
        (ShiftEnclosure.packedEntry (shiftData s w) 0 ScalarField.epsSup.column) ε := by
  intro W
  have weight (j : Fin e) := weightSample_eval s w (s.weights.weights.eps j).weight 1 seed ε σ y d ι
  simp only [epsSumQuery,pairMaps_eval,scalarVector_eval _ _ _ _ weight,scalarQuery_eval]
  rfl

end
end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
