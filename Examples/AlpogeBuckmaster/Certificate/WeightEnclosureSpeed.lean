import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode
open TensorMap (pipeMaps pairMaps)

def driftSq : TensorMap [Vec 3,Vec 3,R0] [R0] :=
  tensorMap [W,y,frame] =>
    letTensor u : R0 := ShiftEnclosure.readAt W 0;
    letTensor v : R0 := ShiftEnclosure.readAt W 1;
    letTensor w : R0 := ShiftEnclosure.readAt W 2;
    letTensor x : R0 := ShiftEnclosure.readAt y 0;
    letTensor z : R0 := ShiftEnclosure.readAt y 1;
    letTensor h : R0 := ShiftEnclosure.readAt y 2;
    letTensor sq : R0 := ∑ᵀ over [u,v,w,x,z,h,frame] =>
      (u+x/2+frame*z)^2+(v+z/2-frame*x)^2+(w+h/2)^2;
    yieldTensors [sq]

def speedMargin : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [sq,b,ε] =>
    letTensor margin : R0 := ∑ᵀ over [sq,b,ε] => b-Expr.sqrt sq+ε;
    yieldTensors [margin]

def speedRows : TensorMap [Vec 3,Vec 3,R0,R0,R0] [R0] :=
  let position : TensorMap [Vec 3,Vec 3,R0,R0,R0] [Vec 3,Vec 3,R0] :=
    tensorMap [W,y,a,_b,_ε] => yieldTensors [W,y,a]
  let bound : TensorMap [Vec 3,Vec 3,R0,R0,R0] [R0,R0] :=
    tensorMap [_W,_y,_a,b,ε] => yieldTensors [b,ε]
  pipeMaps (pairMaps (pipeMaps position driftSq) bound) speedMargin

/-- The program supplies reference velocity, query point, frame, speed
envelope, and the shared positive slack at that same query. -/
def speedCheck (args : TensorMap (P :: T) [Vec 3,Vec 3,R0,R0,R0]) : Region P T :=
  ⟨[[]],pipeMaps args speedRows⟩

end AlpogeBuckmaster.Translation.WeightEnclosure
