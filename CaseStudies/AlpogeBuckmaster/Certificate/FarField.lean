import Certificate.ChartBoundEvaluation
import Certificate.FarFieldDomain
import Certificate.FarFieldStrain
import Certificate.FarFieldVort

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode
open WeightEnclosure (ChartBoundLayout chartBoundInput)

structure Layout (width cells classes eps mu : ℕ) where
  mesh : CellMesh.Layout cells
  walls : TensorMap [CVec width] [CellMesh.Data cells]
  weights : WeightEnclosure.Layout width classes eps mu
  strain : ChartBoundLayout width
  meanGrad : ChartBoundLayout width
  waveGrad : ChartBoundLayout width
  length : ChartBoundLayout width
  shift : ShiftEnclosure.Layout
  reference : TensorMap [CVec width] [ShiftEnclosure.Data shift]
  hessian : TensorMap [CVec width, R0, Vec 3] [DefectFields.H3]
  meanCoefficient : TensorMap [CVec width, R0, R0] [CMat 3 3]

/-- Slack, plane coordinates, time, angle, displacement seed, complex mean
test vector, and Cartesian wave test vector. -/
abbrev Tests := [R0, R0, R0, R0, R0, Vec 3, CVec 3, Vec 3]
abbrev Args (width : ℕ) := CVec width :: Tests

def keep (width : ℕ) : TensorMap (Args width) [CVec width] := .ret (.cons .here .nil)

def slackArg (width : ℕ) : TensorMap (Args width) [R0] := .ret (.cons (.next .here) .nil)

def domainArgs (s : Layout width n c e m) : TensorMap (Args width) (CellMesh.Data n :: PlaneTests) :=
  (keep width |>.pipeMaps s.walls).pairMaps
    (tensorMap [_w, ε, r, z, _σ, _θ, _seed, _v, _u] => yieldTensors [ε,r,z])

def premise (s : Layout width n c e m) : Region (CVec width) Tests :=
  ⟨(exteriorDomain n).shapes, (domainArgs s).pipeMaps (exteriorDomain n).residuals⟩

def rotatedPoint (width : ℕ) : TensorMap (Args width) [Vec 3] :=
  let args : TensorMap (Args width) [R0, R0, R0] :=
    tensorMap [_w, _ε, r, z, _σ, θ, _seed, _v, _u] => yieldTensors [r,z,θ]
  args.pipeMaps cylindricalPoint

/-- The common Cartesian representative of a plane point. -/
def planePointMap (P : TensorTy) : TensorMap [P, R0, R0] [Vec 3] :=
  let args : TensorMap [P, R0, R0] [R0, R0, R0] :=
    tensorMap [_w,r,z] =>
      letTensor θ : R0 := ∑ᵀ over [] => 0;
      yieldTensors [r,z,θ]
  args.pipeMaps cylindricalPoint

def planeQuery (width : ℕ) : TensorMap (Args width) [CVec width, R0, R0] :=
  tensorMap [w, _ε, r, z, _σ, _θ, _seed, _v, _u] => yieldTensors [w,r,z]

def planeBound (L : Fin width) (b : ChartBoundLayout width) : TensorMap [CVec width, R0, R0] [R0] :=
  let table : TensorMap [CVec width, R0, R0] [CVec width] := .ret (.cons .here .nil)
  (table.pairMaps (planePointMap (CVec width))).pipeMaps (chartBoundInput L b)

def strainBound (s : Layout width n c e m) : TensorMap (Args width) [R0] :=
  ((keep width).pairMaps (rotatedPoint width)).pipeMaps (chartBoundInput s.weights.length s.strain)

def waveBound (s : Layout width n c e m) : TensorMap (Args width) [R0] :=
  ((keep width).pairMaps (rotatedPoint width)).pipeMaps (chartBoundInput s.weights.length s.waveGrad)

def meanValue (s : Layout width n c e m) : TensorMap (Args width) [R0] :=
  (planeQuery width).pipeMaps (planeBound s.weights.length s.meanGrad)

def referenceArgs (s : Layout width n c e m) : TensorMap (Args width) (FarFieldStrain.ReferenceInputs s.shift) :=
  let time : TensorMap (Args width) [R0,R0] :=
    tensorMap [_w, ε, _r, _z, σ, _θ, _seed, _v, _u] => yieldTensors [ε,σ]
  let seed : TensorMap (Args width) [Vec 3] :=
    tensorMap [_w, _ε, _r, _z, _σ, _θ, seed, _v, _u] => yieldTensors [seed]
  ((keep width).pipeMaps s.reference).pairMaps
    ((strainBound s).pairMaps (time.pairMaps ((rotatedPoint width).pairMaps seed)))

def hessianQuery (width : ℕ) : TensorMap (Args width) [CVec width, R0, Vec 3] :=
  let head : TensorMap (Args width) [CVec width, R0] :=
    tensorMap [w, _ε, _r, _z, σ, _θ, _seed, _v, _u] => yieldTensors [w,σ]
  head.pairMaps (rotatedPoint width)

def waveArgs (s : Layout width n c e m) :
    TensorMap (Args width) [DefectFields.H3, CMat 3 3, R0, Vec 3, R0, R0] :=
  let dir : TensorMap (Args width) [R0, Vec 3] :=
    tensorMap [_w, _ε, _r, _z, _σ, θ, _seed, _v, u] => yieldTensors [θ,u]
  ((hessianQuery width).pipeMaps s.hessian).pairMaps
    (((planeQuery width).pipeMaps s.meanCoefficient).pairMaps
      (dir.pairMaps ((waveBound s).pairMaps (slackArg width))))

def meanArgs (s : Layout width n c e m) : TensorMap (Args width) [CMat 3 3, CVec 3, R0, R0] :=
  let dir : TensorMap (Args width) [CVec 3] :=
    tensorMap [_w, _ε, _r, _z, _σ, _θ, _seed, v, _u] => yieldTensors [v]
  ((planeQuery width).pipeMaps s.meanCoefficient).pairMaps
    (dir.pairMaps ((meanValue s).pairMaps (slackArg width)))

def signArgs (s : Layout width n c e m) : TensorMap (Args width) [R0, R0, R0, R0, R0] :=
  (strainBound s).pairMaps ((meanValue s).pairMaps
    (((planeQuery width).pipeMaps (planeBound s.weights.length s.waveGrad)).pairMaps
      (((planeQuery width).pipeMaps (planeBound s.weights.length s.length)).pairMaps (slackArg width))))

def signs : TensorMap [R0, R0, R0, R0, R0] [R0, R0, R0, R0] :=
  tensorMap [strain, mean, wave, length, ε] =>
    letTensor a : R0 := ∑ᵀ over [strain, ε] => strain+ε;
    letTensor b : R0 := ∑ᵀ over [mean, ε] => mean+ε;
    letTensor d : R0 := ∑ᵀ over [wave, ε] => wave+ε;
    yieldTensors [a,b,d,length]

def readStep (s : ShiftEnclosure.Layout) : TensorMap [ShiftEnclosure.Data s] [R0] :=
  tensorMap [w] =>
    letTensor step : R0 := ShiftEnclosure.readAt w (ShiftEnclosure.offStep s);
    yieldTensors [step]

def stepValue (s : Layout width n c e m) : TensorMap (Args width) [R0] :=
  ((keep width).pipeMaps s.reference).pipeMaps (readStep s.shift)

def chartRegion (s : Layout width n c e m) : Region (CVec width) Tests :=
  let base := WeightEnclosure.chartCheck s.weights
  ⟨base.shapes, ((keep width).pairMaps (slackArg width)).pipeMaps base.residuals⟩

abbrev LabelScalar : TensorTy := ⟨.int, []⟩

/-- The exterior charge evaluator ignores the mode label. Both covers can
reuse these four plane-point evaluations on the same candidate. -/
def exteriorChargesMap (s : Layout width n c e m) :
    TensorMap [CVec width, LabelScalar, LabelScalar, R0, R0] [R0, R0, R0, R0] :=
  let query : TensorMap [CVec width, LabelScalar, LabelScalar, R0, R0] [CVec width, R0, R0] :=
    tensorMap [w, _a, _b, r, z] => yieldTensors [w,r,z]
  let L := s.weights.length
  query.pipeMaps ((planeBound L s.strain).pairMaps ((planeBound L s.meanGrad).pairMaps
    ((planeBound L s.waveGrad).pairMaps (planeBound L s.length))))

/-- All three form bounds read the same exterior point and chart data. The
Hessian and zero-mode tensor programs are checked against their paper values
by the soundness theorem. -/
def certificate (s : Layout width n c e m) : Certificate (CVec width) Tests where
  premise := premise s
  conclusion := (chartRegion s).inter <|
    (⟨[[]], stepValue s⟩ : Region (CVec width) Tests).inter <|
    (⟨[[],[],[],[]], (signArgs s).pipeMaps signs⟩ : Region (CVec width) Tests).inter <|
    (⟨[[]], (referenceArgs s).pipeMaps (FarFieldStrain.referenceSecants s.shift)⟩ : Region (CVec width) Tests).inter <|
    (⟨[[]], (meanArgs s).pipeMaps FarFieldVort.mean⟩ : Region (CVec width) Tests).inter
    ⟨[[]], (waveArgs s).pipeMaps FarFieldVort.wave⟩

end AlpogeBuckmaster.Translation.FarField
