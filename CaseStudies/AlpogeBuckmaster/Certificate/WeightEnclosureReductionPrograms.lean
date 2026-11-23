import Certificate.WeightEnclosureReduction
import Certificate.WeightEnclosureScalarEvaluation
import Certificate.WeightEnclosureFrames
import Certificate.WeightEnclosureChart
import Certificate.FourierReferenceSecant
import Certificate.InstanceScalars
import Certificate.WeightEnclosureClass
import Certificate.WeightDerivativeShareHat
import Certificate.ReferenceFarField

namespace AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
open NumericalCertificates RealNode ComplexNode InstanceData
open private flattenIncrement from Certificate.FourierReferenceSecant

abbrev Inputs (s : Reduction.Layout n width c e m) := Reduction.Data s :: EnclosureTests (Parameters s)
abbrev shiftLayout (s : Reduction.Layout n width c e m) := (Reduction.rowLayout s).rowShift.shift

def referenceInput (s : Reduction.Layout n width c e m) :
    TensorMap [Reduction.Data s] [ReferenceInstantiation.Data s.base.base.base] :=
  let b := s.base.base
  let a := b.base
  (Reduction.potentialInput s).pipeMaps
    ((AppendBlock.prefixMap (LinkedPotentials.width b) b.extraWidth).pipeMaps
      (AppendBlock.prefixMap (ReductionCandidate.width a) (ReductionCandidate.linksWidth a)))

def packedShape (s : Reduction.Layout n width c e m) :
    TensorMap [Reduction.Data s] [ShapeValues.Data (shiftLayout s)] :=
  (InstanceScalars.shapeInput s).pipeMaps (ShapeCandidate.shapeInput (Reduction.rowLayout s))

def packedShift (s : Reduction.Layout n width c e m) :
    TensorMap [Reduction.Data s] [ShiftEnclosure.Data (shiftLayout s)] :=
  (InstanceScalars.shapeInput s).pipeMaps (ShapeCandidate.shiftInput (Reduction.rowLayout s))

def dataQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Reduction.Data s] :=
  .ret (.cons .here .nil)

def timePoint (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [R0,Vec 3] :=
  tensorMap [_w,_ε,_q,σ,y,_d,_ι] => yieldTensors [σ,y]

def slackQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [R0] :=
  tensorMap [_w,ε,_q,_σ,_y,_d,_ι] => yieldTensors [ε]

def weightPoint (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [CVec width,Vec 3] :=
  ((dataQuery s).pipeMaps (weightInput s)).pairMaps
    (tensorMap [_w,_ε,_q,_σ,y,_d,_ι] => yieldTensors [y])

def projectedParameter (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Vec (Parameters s)] :=
  (((dataQuery s).pipeMaps (packedShift s)).pairMaps
    (tensorMap [_w,_ε,seed,_σ,_y,_d,_ι] => yieldTensors [seed])).pipeMaps
    (ShiftEnclosure.projectSeed (shiftLayout s))

def periodQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [R0] :=
  (((dataQuery s).pipeMaps (packedShape s)).pairMaps (projectedParameter s)).pipeMaps
    ((ShapeValues.frequency (shiftLayout s)).pipeMaps inverseScalar)

def frameQuery (s : Reduction.Layout n width c e m) (f : FrameLayout width (Parameters s) p)
    (i : Fin p) : TensorMap (Inputs s) [R0] :=
  (((dataQuery s).pipeMaps (weightInput s)).pairMaps (projectedParameter s)).pipeMaps (affineFrame f i)

def scalarQuery (s : Reduction.Layout n width c e m) (f : ScalarField) : TensorMap (Inputs s) [R0] :=
  ((dataQuery s).pipeMaps (packedShift s)).pipeMaps (tensorMap [w] =>
    letTensor a : R0 := ShiftEnclosure.readAt w f.column;
    yieldTensors [a])

def harmonicBound (s : Reduction.Layout n width c e m)
    (select : HarmonicLayout width → ChartBoundLayout width) (β : Label) :
    TensorMap (Inputs s) [R0] :=
  match s.weights.bounds.harmonics.find? (fun h => h.label == β) with
  | some h => (weightPoint s).pipeMaps (chartBoundInput s.weights.weights.length (select h))
  | none => tensorMap [_w,_ε,_q,_σ,_y,_d,_ι] =>
      letTensor zero : R0 := ∑ᵀ over [] => 0;
      yieldTensors [zero]

def velocityAmplitude (s : Reduction.Layout n width c e m) (β : Label) :
    TensorMap (Inputs s) [CVec 3,R0,R0] :=
  let velocity := (((dataQuery s).pipeMaps (referenceInput s)).pairMaps (timePoint s)).pipeMaps
    (FourierReference.referenceVelocityMap s.base.base.base β)
  velocity.pairMaps ((harmonicBound s HarmonicLayout.velocity β).pairMaps (slackQuery s))

def modalHessianQuery (s : Reduction.Layout n width c e m) (β : Label) :
    TensorMap (Inputs s) [FarFieldVort.HessianMode] :=
  let l := s.base.base.base
  let chart := ReferenceInstantiation.chart l
  let profile := ((dataQuery s).pipeMaps (referenceInput s)).pipeMaps (ReferenceInstantiation.referenceInput l)
  let point : TensorMap (Inputs s) [Vec chart.parameters,R0,Vec 3] :=
    tensorMap [_w,_ε,_q,σ,y,_d,_ι] =>
      letTensor zero : Vec chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [zero,σ,y]
  (profile.pairMaps point).pipeMaps (ProfileField.hessianModeMap chart (ReferenceInstantiation.members l) β)

def modalVorticityGradientAmplitude (s : Reduction.Layout n width c e m) (β : Label) :
    TensorMap (Inputs s) [CVec 9,R0,R0] :=
  ((modalHessianQuery s β).pipeMaps (FarFieldVort.curlMode.pipeMaps flattenIncrement)).pairMaps
    ((harmonicBound s HarmonicLayout.vorticityGradient β).pairMaps (slackQuery s))

def directionQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Vec 3] :=
  tensorMap [_w,_ε,_q,_σ,_y,d,_ι] => yieldTensors [d]

def matrixActionComplex : TensorMap [Mat 3 3,Vec 3] [CVec 3] :=
  tensorMap [G,d] =>
    letTensor result : CVec 3 := ∑ᵀ (i) over [G[i,j] as a,d[j] as b] => Expr.toComplex (a*b);
    yieldTensors [result]

def scaledChartBound : TensorMap [R0,Vec 3] [R0] :=
  tensorMap [b,d] =>
    letTensor sq : R0 := ShiftEnclosure.normSq d;
    letTensor result : R0 := ∑ᵀ over [sq,b] => b*Expr.sqrt sq;
    yieldTensors [result]

def physicalVorticityGradientAmplitude (s : Reduction.Layout n width c e m) :
    TensorMap (Inputs s) [CVec 3,R0,R0] :=
  let hessian := (((dataQuery s).pipeMaps (referenceInput s)).pairMaps (timePoint s)).pipeMaps
    (FarField.referenceHessian s.base.base.base)
  let sample := ((hessian.pipeMaps FarFieldVort.vortGradient).pairMaps (directionQuery s)).pipeMaps matrixActionComplex
  let bound := ((weightPoint s).pipeMaps (chartBoundInput s.weights.weights.length
    s.weights.bounds.supVorticityGradient)).pairMaps (directionQuery s)
  sample.pairMaps ((bound.pipeMaps scaledChartBound).pairMaps (slackQuery s))

def speedQuery (s : Reduction.Layout n width c e m) (f : FrameLayout width (Parameters s) p)
    (i : Fin p) (b : ChartBoundLayout width) : TensorMap (Inputs s) [Vec 3,Vec 3,R0,R0,R0] :=
  let head := ((dataQuery s).pipeMaps (packedShift s)).pairMaps ((dataQuery s).pipeMaps (weightInput s))
  referenceSpeedInputs (shiftLayout s) s.weights.weights.length b
    (head.pairMaps ((timePoint s).pairMaps ((frameQuery s f i).pairMaps (slackQuery s))))

def consScalar (n : ℕ) : TensorMap [R0,Vec n] [Vec (n+1)] :=
  tensorMap [a,tail] =>
    letTensor head : Vec (n+1) := ∑ᵀ (i) over [a] => δ[i,0]*a;
    letTensor rest : Vec (n+1) := ∑ᵀ (i) over [tail[j] as z] => δ[i,j+1]*z;
    letTensor out : Vec (n+1) := ∑ᵀ (i) over [head[i] as h,rest[i] as t] => h+t;
    yieldTensors [out]

/-- Collect a finite indexed family of scalar maps on the same input. -/
def scalarVector : (n : ℕ) → (Fin n → TensorMap Γ [R0]) → TensorMap Γ [Vec n]
  | 0, _ => .bind (t := Vec 0) (∑ᵀ (i) over [] => 0) (.ret (.cons .here .nil))
  | n+1, f => ((f 0).pairMaps (scalarVector n (fun i => f i.succ))).pipeMaps (consScalar n)

def weightSample (s : Reduction.Layout n width c e m) (b : ScalarBlock width) (decay : ℕ) :
    TensorMap (Inputs s) [R0] :=
  (weightPoint s).pipeMaps (chartScalarInput s.weights.weights.length b decay)

def muRatioQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Vec m,Vec m,R0,R0,R0] :=
  (scalarVector m (fun j => weightSample s (s.weights.weights.mu j).weight 2)).pairMaps
    ((scalarVector m (frameQuery s s.weights.muFrame)).pairMaps
      ((periodQuery s).pairMaps ((scalarQuery s .ratio).pairMaps (slackQuery s))))

def epsSumQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Vec e,R0,R0] :=
  (scalarVector e (fun j => weightSample s (s.weights.weights.eps j).weight 1)).pairMaps
    ((scalarQuery s .epsSup).pairMaps (slackQuery s))

def epsGradSumQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Vec e,R0,R0] :=
  (scalarVector e (fun j => (weightPoint s).pipeMaps
    (packedGradientBoundMap s.weights.weights.length (s.weights.weights.eps j).weight 1))).pairMaps
      ((scalarQuery s .epsGradSup).pairMaps (slackQuery s))

def convectionQuery (s : Reduction.Layout n width c e m) : TensorMap (Inputs s) [Vec 2,R0,R0] :=
  let args := (weightPoint s).pairMaps
    (tensorMap [_w,_ε,_q,_σ,_y,_d,ι] => yieldTensors [ι] : TensorMap (Inputs s) [Flags 2])
  let samples : Fin 2 → TensorMap (Inputs s) [R0] := fun i =>
    args.pipeMaps (Fin.cases (convDMap s.weights.weights)
      (fun _ => packedShareHatMap s.weights.weights s.weights.bounds) i)
  let limit : TensorMap (Inputs s) [R0] := tensorMap [_w,_ε,_q,_σ,_y,_d,_ι] =>
    letTensor one : R0 := ∑ᵀ over [] => 1;
    yieldTensors [one]
  (scalarVector 2 samples).pairMaps (limit.pairMaps (slackQuery s))

private def emptyAmplitude (s : Reduction.Layout n width c e m) (dim : ℕ) :
    TensorMap (Inputs s) [CVec dim,R0,R0] :=
  tensorMap [_w,ε,_q,_σ,_y,_d,_ι] =>
    letTensor z : CVec dim := ∑ᵀ (i) over [] => 0;
    letTensor bound : R0 := ∑ᵀ over [] => 0;
    yieldTensors [z,bound,ε]

/-- All direct rows read the original candidate through shared projections.
The first-derivative amplitudes are handled by the separate secant checks. -/
def sharedPrograms (s : Reduction.Layout n width c e m) :
    EnclosurePrograms (Reduction.Data s) (Parameters s) e m where
  ampW := velocityAmplitude s
  ampGradW := fun _ => emptyAmplitude s 9
  ampVort := fun _ => emptyAmplitude s 3
  ampGradVort := modalVorticityGradientAmplitude s
  supVort := emptyAmplitude s 3
  supGradVort := physicalVorticityGradientAmplitude s
  epsSpeed := fun i => speedQuery s s.weights.epsFrame i (s.weights.bounds.epsSpeed i)
  muSpeed := fun i => speedQuery s s.weights.muFrame i (s.weights.bounds.muSpeed i)
  epsFrame := fun i => (periodQuery s).pairMaps (frameQuery s s.weights.epsFrame i)
  muFrame := fun i => (periodQuery s).pairMaps (frameQuery s s.weights.muFrame i)
  muRatio := muRatioQuery s
  epsSum := epsSumQuery s
  epsGradSum := epsGradSumQuery s
  conv := convectionQuery s

end AlpogeBuckmaster.Translation.WeightEnclosure.Cumulative
