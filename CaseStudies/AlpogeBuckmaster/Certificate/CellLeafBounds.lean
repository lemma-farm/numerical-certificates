import Certificate.ComplexNode
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.CellLeafBounds
open NumericalCertificates RealNode ComplexNode

private def sq (z : Expr V .complex) := z.re ^ 2 + z.im ^ 2
private def conj (z : Expr V .complex) := Expr.pair z.re (-z.im)

def gradientSlots (s : Slot Γ (CMat 3 3)) : Step Γ (CVec 12) :=
  ∑ᵀ (i) over [s[a,b] as z] => δ[i, 3*a+b] * z

def velocitySlots (v : Slot Γ (CVec 3)) : Step Γ (CVec 12) :=
  ∑ᵀ (i) over [v[j] as z] => δ[i, 9+j] * z

def pairField : TensorMap [CMat 3 3, CVec 3] [CVec 12] :=
  tensorMap [s,v] =>
    letTensor sg : CVec 12 := gradientSlots s;
    letTensor vv : CVec 12 := velocitySlots v;
    letTensor u : CVec 12 := ∑ᵀ (i) over [sg[i],vv[i]] => sg+vv;
    yieldTensors [u]

def curl (s : Slot Γ (CMat 3 3)) : Step Γ (CVec 3) :=
  ∑ᵀ (i) over [s[a,b] as z] =>
    Expr.toComplex (δ[a,(i+2)%3]*δ[b,(i+1)%3] - δ[a,(i+1)%3]*δ[b,(i+2)%3]) * z

def vectorSq (u : Slot Γ (CVec 3)) : Step Γ R0 :=
  ∑ᵀ over [u[i] as z] => sq z

def gradientSq (s : Slot Γ (CMat 3 3)) : Step Γ R0 :=
  ∑ᵀ over [s[a,b] as z] => sq z

def metric : TensorMap [CMat 3 3,CVec 3] [R0,R0,R0] :=
  tensorMap [s,v] =>
    letTensor c : CVec 3 := curl s;
    letTensor cc : R0 := vectorSq c;
    letTensor ss : R0 := gradientSq s;
    letTensor vv : R0 := vectorSq v;
    yieldTensors [cc,ss,vv]

def sesq (A : Slot Γ (CMat 12 12)) (u : Slot Γ (CVec 12)) : Step Γ R0 :=
  ∑ᵀ over [A[i,j] as c, u[i] as x, u[j] as y] => (conj x * c * y).re

/-- The coefficient triple is ordered by curl, derivative, and velocity. -/
def charge (d : Slot Γ (Vec 3)) (c g v : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [d[i] as x,c,g,v] => x*(δ[i,0]*c + δ[i,1]*g + δ[i,2]*v)

abbrev MatrixArgs := [CMat 12 12, Vec 3, Vec 3, CMat 3 3, CVec 3, R0]
abbrev PointwiseArgs := [CMat 12 12, Vec 3, Vec 3, Vec 4, R0, CMat 3 3, CVec 3, R0]

def matrixSample : TensorMap MatrixArgs [CMat 3 3,CVec 3] :=
  tensorMap [_A,_coef,_box,s,v,_ε] => yieldTensors [s,v]

def pointwiseSample : TensorMap PointwiseArgs [CMat 3 3,CVec 3] :=
  tensorMap [_A,_box,_absorb,_charges,_rHat,s,v,_ε] => yieldTensors [s,v]

def matrixParameters : TensorMap MatrixArgs [CMat 12 12,Vec 3,Vec 3,R0] :=
  tensorMap [A,coef,box,_s,_v,ε] => yieldTensors [A,coef,box,ε]

def pointwiseParameters : TensorMap PointwiseArgs [CMat 12 12,Vec 3,Vec 3,Vec 4,R0,R0] :=
  tensorMap [A,box,absorb,charges,rHat,_s,_v,ε] => yieldTensors [A,box,absorb,charges,rHat,ε]

def matrixParts : TensorMap [CVec 12,R0,R0,R0,CMat 12 12,Vec 3,Vec 3,R0] [R0,R0,R0,R0] :=
  tensorMap [u,c,g,v,A,coef,box,ε] =>
    letTensor a : R0 := sesq A u;
    letTensor p : R0 := charge coef c g v;
    letTensor b : R0 := charge box c g v;
    yieldTensors [a,p,b,ε]

def matrixMargin : TensorMap [R0,R0,R0,R0] [R0] :=
  tensorMap [a,p,b,ε] =>
    letTensor margin : R0 := ∑ᵀ over [a,p,b,ε] => p-b-a+ε;
    yieldTensors [margin]

/-- Matrix upper bound at a fixed point of one leaf. -/
def matrix : TensorMap MatrixArgs [R0] :=
  ((matrixSample.pipeMaps pairField).pairMaps ((matrixSample.pipeMaps metric).pairMaps matrixParameters)).pipeMaps
    (matrixParts.pipeMaps matrixMargin)

def loss (c g v lam p d l : Slot Γ R0) : Step Γ R0 :=
  ∑ᵀ over [c,g,v,lam,p,d,l] =>
    let κ := Expr.sqrt (7/2)
    lam*c + κ*p*Expr.sqrt g*Expr.sqrt v + (1/2)*κ*d*(l*g+v/l)

def pointwiseParts :
    TensorMap [CVec 12,R0,R0,R0,CMat 12 12,Vec 3,Vec 3,Vec 4,R0,R0] [R0,R0,R0,R0,R0,R0] :=
  tensorMap [u,c,g,v,A,box,absorb,ch,rHat,ε] =>
    letTensor a : R0 := sesq A u;
    letTensor b : R0 := charge box c g v;
    letTensor h : R0 := charge absorb c g v;
    letTensor lam : R0 := ShiftEnclosure.readAt ch 0;
    letTensor p : R0 := ShiftEnclosure.readAt ch 1;
    letTensor d : R0 := ShiftEnclosure.readAt ch 2;
    letTensor l : R0 := ShiftEnclosure.readAt ch 3;
    letTensor w : R0 := loss c g v lam p d l;
    yieldTensors [a,b,h,w,rHat,ε]

def pointwiseMargin : TensorMap [R0,R0,R0,R0,R0,R0] [R0] :=
  tensorMap [a,b,h,w,rHat,ε] =>
    letTensor margin : R0 := ∑ᵀ over [a,b,h,w,rHat,ε] => rHat*(a-w-b)+h+ε;
    yieldTensors [margin]

/-- Pointwise lower bound away from the axis. The caller supplies the decoded
radial factor, and aggregates or restricts the test to the paper's domain. -/
def pointwise : TensorMap PointwiseArgs [R0] :=
  ((pointwiseSample.pipeMaps pairField).pairMaps ((pointwiseSample.pipeMaps metric).pairMaps pointwiseParameters)).pipeMaps
    (pointwiseParts.pipeMaps pointwiseMargin)

end AlpogeBuckmaster.Translation.CellLeafBounds
