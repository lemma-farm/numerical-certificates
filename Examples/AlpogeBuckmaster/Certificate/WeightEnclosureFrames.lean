import Certificate.InstanceDataFrames
import Certificate.ShapeValues

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode InstanceData
open TensorMap (pipeMaps pairMaps)

def frameProduct (address : Fin width) (j : Fin k) : TensorMap [CVec width,Vec k] [R0] :=
  tensorMap [w,q] =>
    letTensor a : R0 := CellRows.endpoint w address;
    letTensor x : R0 := ShiftEnclosure.readAt q j;
    letTensor term : R0 := ∑ᵀ over [a,x] => a*x;
    yieldTensors [term]

def addScalars : TensorMap [R0,R0] [R0] :=
  tensorMap [u,v] =>
    letTensor sum : R0 := ∑ᵀ over [u,v] => u+v;
    yieldTensors [sum]

def frameFold (f : FrameLayout width k n) (i : Fin n) : List (Fin k) → TensorMap [CVec width,Vec k] [R0]
  | [] => tensorMap [w,_q] =>
      letTensor c : R0 := CellRows.endpoint w (f i (Fin.last k));
      yieldTensors [c]
  | j :: js => pipeMaps (pairMaps (frameProduct (f i j.castSucc) j) (frameFold f i js)) addScalars

def affineFrame (f : FrameLayout width k n) (i : Fin n) : TensorMap [CVec width,Vec k] [R0] :=
  frameFold f i (List.finRange k)

def inverseScalar : TensorMap [R0] [R0] :=
  tensorMap [x] =>
    letTensor reciprocal : R0 := ∑ᵀ over [x] => 1/x;
    yieldTensors [reciprocal]

/-- A frame and the paper period use the same projected parameter, while
reading their coefficient blocks from the shared instance. -/
def periodFrame (s : ShiftEnclosure.Layout) (f : FrameLayout width s.chart.parameters n) (i : Fin n) :
    TensorMap [ShapeValues.Data s,CVec width,Vec s.chart.parameters] [R0,R0] :=
  let period : TensorMap [ShapeValues.Data s,CVec width,Vec s.chart.parameters]
      [ShapeValues.Data s,Vec s.chart.parameters] :=
    tensorMap [shape,_w,q] => yieldTensors [shape,q]
  let frame : TensorMap [ShapeValues.Data s,CVec width,Vec s.chart.parameters] [CVec width,Vec s.chart.parameters] :=
    tensorMap [_shape,w,q] => yieldTensors [w,q]
  pairMaps (pipeMaps period (pipeMaps (ShapeValues.frequency s) inverseScalar))
    (pipeMaps frame (affineFrame f i))

end AlpogeBuckmaster.Translation.WeightEnclosure
