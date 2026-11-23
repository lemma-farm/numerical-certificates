import Certificate.FourierReference
import Certificate.CellLeafBounds
import Certificate.WeightEnclosureChart

namespace AlpogeBuckmaster.Translation.FourierReference

open NumericalCertificates RealNode ComplexNode WeightEnclosure
open InstantiationCandidate (Layout)

private def velocityQuery (j : Fin 3) : TensorMap [P,R0,Vec 3,R0] [P,R0,Vec 3] :=
  tensorMap [w,σ,y,h] =>
    letTensor p : Vec 3 := ∑ᵀ (i) over [y[i] as v,h] => v + δ[i, .integer j.val] * h;
    yieldTensors [w,σ,p]

private def incrementMatrix : TensorMap [CVec 3,CVec 3,CVec 3,CVec 3] [CMat 3 3] :=
  tensorMap [base,x,y,z] =>
    letTensor out : CMat 3 3 := ∑ᵀ (i,j) over [base[i] as v,x[i] as a,y[i] as b,z[i] as c] =>
      δ[j,0]*a + δ[j,1]*b + δ[j,2]*c - v;
    yieldTensors [out]

/-- Evaluate the base point once and one point along each Cartesian axis.
Keep the differences undivided in the certificate. -/
def velocityIncrements (v : TensorMap [P,R0,Vec 3] [CVec 3]) :
    TensorMap [P,R0,Vec 3,R0] [CMat 3 3] :=
  let base : TensorMap [P,R0,Vec 3,R0] [P,R0,Vec 3] :=
    tensorMap [w,σ,y,_h] => yieldTensors [w,σ,y]
  (((base.pipeMaps v).pairMaps ((velocityQuery 0).pipeMaps v)).pairMaps
    (((velocityQuery 1).pipeMaps v).pairMaps ((velocityQuery 2).pipeMaps v))).pipeMaps incrementMatrix

private def flattenIncrement : TensorMap [CMat 3 3] [CVec 9] :=
  tensorMap [A] =>
    letTensor out : CVec 9 := ∑ᵀ (k) over [A[i,j] as z] => δ[k,3*i+j] * z;
    yieldTensors [out]

private def curlIncrement : TensorMap [CMat 3 3] [CVec 3] :=
  tensorMap [A] =>
    letTensor out : CVec 3 := CellLeafBounds.curl A;
    yieldTensors [out]

def gradientIncrementMap (v : TensorMap [P,R0,Vec 3] [CVec 3]) :
    TensorMap [P,R0,Vec 3,R0] [CVec 9] :=
  (velocityIncrements v).pipeMaps flattenIncrement

def curlIncrementMap (v : TensorMap [P,R0,Vec 3] [CVec 3]) :
    TensorMap [P,R0,Vec 3,R0] [CVec 3] :=
  (velocityIncrements v).pipeMaps curlIncrement

private def complexLift : TensorMap [Vec 3] [CVec 3] :=
  tensorMap [v] =>
    letTensor z : CVec 3 := ∑ᵀ (i) over [v[i] as a] => Expr.toComplex a;
    yieldTensors [z]

/-- Sample the physical velocity from the same reference table as its modes.
It enters the curl check as a complex vector with zero imaginary part. -/
def referenceFieldMap (s : Layout n) :
    TensorMap [ReferenceInstantiation.Data s,R0,Vec 3] [CVec 3] :=
  let c := ReferenceInstantiation.chart s
  let keep : TensorMap [ReferenceInstantiation.Data s,R0,Vec 3] [ReferenceInstantiation.Data s] :=
    .ret (.cons .here .nil)
  let query : TensorMap [ReferenceInstantiation.Data s,R0,Vec 3] [Vec c.parameters,R0,Vec 3] :=
    tensorMap [_w,σ,y] =>
      letTensor q : Vec c.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [q,σ,y]
  (((keep.pipeMaps (ReferenceInstantiation.referenceInput s)).pairMaps query).pipeMaps
    (ProfileField.evaluate c (ReferenceInstantiation.members s))).pipeMaps complexLift

private def scaledAllowance (n : ℕ) : TensorMap [CVec n,R0,R0,R0,R0] [CVec n,R0,R0] :=
  tensorMap [u,b,h,curvature,ε] =>
    letTensor margin : R0 := ∑ᵀ over [b,h,curvature] => h*(b+h*curvature);
    yieldTensors [u,margin,ε]

/-- A positive step tests an undivided increment against the envelope and a
local quadratic remainder. The certificate premise restricts the step range. -/
def secantAmplitudeCheck (n : ℕ) (source : TensorMap (P :: T) [CVec n,R0,R0,R0,R0]) : Region P T :=
  amplitudeCheck n (source.pipeMaps (scaledAllowance n))

/-- Sample the chart envelope at the base of the secant. The supplied source
packs weights, increment, point, step size, curvature allowance and slack. -/
def chartSecantInputs (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [CVec width,CVec n,Vec 3,R0,R0,R0]) :
    TensorMap Γ [CVec n,R0,R0,R0,R0] :=
  let value : TensorMap [CVec width,CVec n,Vec 3,R0,R0,R0] [CVec n] :=
    tensorMap [_w,u,_y,_h,_curvature,_ε] => yieldTensors [u]
  let point : TensorMap [CVec width,CVec n,Vec 3,R0,R0,R0] [CVec width,Vec 3] :=
    tensorMap [w,_u,y,_h,_curvature,_ε] => yieldTensors [w,y]
  let tail : TensorMap [CVec width,CVec n,Vec 3,R0,R0,R0] [R0,R0,R0] :=
    tensorMap [_w,_u,_y,h,curvature,ε] => yieldTensors [h,curvature,ε]
  source.pipeMaps (value.pairMaps ((point.pipeMaps (chartBoundInput length b)).pairMaps tail))

end AlpogeBuckmaster.Translation.FourierReference
