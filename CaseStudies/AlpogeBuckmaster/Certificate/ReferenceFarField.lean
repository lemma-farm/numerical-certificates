import Certificate.ProfileHessian
import Certificate.ReferenceInstantiation

namespace AlpogeBuckmaster.Translation.FarField

open NumericalCertificates RealNode ComplexNode
open ReferenceInstantiation (chart members)
open private pull from Certificate.AppendBlock

private def shapeTableInput (s : InstantiationCandidate.Layout n) :
    TensorMap [ReferenceInstantiation.Data s] [ShapeCandidate.Data (ReferenceInstantiation.rowLayout s)] :=
  (ReferenceInstantiation.baseInput s).pipeMaps <|
    (AppendBlock.prefixMap (InstantiationCandidate.width s) (InstantiationCandidate.pressureWidth s)).pipeMaps
      (AdjointCandidate.baseInput s.base)

def referenceShiftInput (s : InstantiationCandidate.Layout n) :
    TensorMap [ReferenceInstantiation.Data s] [ShiftEnclosure.Data s.base.base.rowShift.shift] :=
  (shapeTableInput s).pipeMaps (ShapeCandidate.shiftInput (ReferenceInstantiation.rowLayout s))

def referenceWalls (s : InstantiationCandidate.Layout n) : TensorMap [ReferenceInstantiation.Data s] [CellMesh.Data n] :=
  let R := ReferenceInstantiation.rowLayout s
  (shapeTableInput s).pipeMaps <| (ShapeCandidate.baseInput R).pipeMaps <|
    (RowActuators.rowInput R).pipeMaps <| tensorMap [w] =>
      letTensor rows : RowFamily.Data R.rowShift.rows := RowShift.rowView R.rowShift w;
      letTensor walls : CellMesh.Data n := RowFamily.takePrefix rows;
      yieldTensors [walls]

def referenceHessian (s : InstantiationCandidate.Layout n) :
    TensorMap [ReferenceInstantiation.Data s,R0,Vec 3] [DefectFields.H3] :=
  let keep : TensorMap [ReferenceInstantiation.Data s,R0,Vec 3] [ReferenceInstantiation.Data s] :=
    .ret (.cons .here .nil)
  let point : TensorMap [ReferenceInstantiation.Data s,R0,Vec 3] [Vec (chart s).parameters,R0,Vec 3] :=
    tensorMap [_w,σ,y] =>
      letTensor q : Vec (chart s).parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [q,σ,y]
  ((keep.pipeMaps (ReferenceInstantiation.referenceInput s)).pairMaps point).pipeMaps
    (ProfileField.givenHessianMap (chart s) (members s))

def referenceMeanCoefficient (s : InstantiationCandidate.Layout n) :
    TensorMap [ReferenceInstantiation.Data s,R0,R0] [CMat 3 3] :=
  let keep : TensorMap [ReferenceInstantiation.Data s,R0,R0] [ReferenceInstantiation.Data s] :=
    .ret (.cons .here .nil)
  let point : TensorMap [ReferenceInstantiation.Data s,R0,R0] [Vec (chart s).parameters,R0,R0] :=
    tensorMap [_w,r,z] =>
      letTensor q : Vec (chart s).parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [q,r,z]
  ((keep.pipeMaps (ReferenceInstantiation.referenceInput s)).pairMaps point).pipeMaps
    (ProfileField.meanVorticityMap (chart s) (members s))

structure ReferenceBounds (width c e m : ℕ) where
  weights : WeightEnclosure.Layout width c e m
  strain : WeightEnclosure.ChartBoundLayout width
  meanGrad : WeightEnclosure.ChartBoundLayout width
  waveGrad : WeightEnclosure.ChartBoundLayout width
  length : WeightEnclosure.ChartBoundLayout width

/-- Use one projected packed reference for the mesh, secants, physical
Hessian and zero Fourier coefficient. The four envelope tables are described
by their slots in the common parent. -/
def onReference (s : InstantiationCandidate.Layout n) (input : TensorMap [CVec width] [ReferenceInstantiation.Data s])
    (b : ReferenceBounds width c e m) : FarField.Layout width n c e m where
  mesh := s.base.base.rowShift.mesh
  walls := input.pipeMaps (referenceWalls s)
  weights := b.weights
  strain := b.strain
  meanGrad := b.meanGrad
  waveGrad := b.waveGrad
  length := b.length
  shift := s.base.base.rowShift.shift
  reference := input.pipeMaps (referenceShiftInput s)
  hessian :=
    let ref : TensorMap [CVec width,R0,Vec 3] [CVec width] := .ret (.cons .here .nil)
    let point : TensorMap [CVec width,R0,Vec 3] [R0,Vec 3] :=
      tensorMap [_w,σ,y] => yieldTensors [σ,y]
    ((ref.pipeMaps input).pairMaps point).pipeMaps (referenceHessian s)
  meanCoefficient :=
    let ref : TensorMap [CVec width,R0,R0] [CVec width] := .ret (.cons .here .nil)
    let point : TensorMap [CVec width,R0,R0] [R0,R0] :=
      tensorMap [_w,r,z] => yieldTensors [r,z]
    ((ref.pipeMaps input).pairMaps point).pipeMaps (referenceMeanCoefficient s)

end AlpogeBuckmaster.Translation.FarField
