import Certificate.WeightCartesianChartBasis
import Certificate.ShiftEnclosure

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode

private abbrev ChartGeometry := [Vec 3,Vec 3,Mat 3 3,Mat 3 3]

private def chartGeometry : TensorMap [Vec 3,R0,R0] ChartGeometry :=
  (ProfileKey.cartesianRadialChart.pairMaps ProfileKey.cartesianHeightChart).pairMaps chartSecondBasis

abbrev WeightCartesianInputs := [R0,R0,R0,R0,R0,R0,Vec 3,R0]

private def weightGeometryInputs : TensorMap WeightCartesianInputs [Vec 3,R0,R0] :=
  tensorMap [_f,_ft,_fx,_ftt,_ftx,_fxx,y,L] =>
    letTensor sq : R0 := ShiftEnclosure.normSq y;
    letTensor r : R0 := ∑ᵀ over [sq] => Expr.sqrt sq;
    yieldTensors [y,r,L]

private def weightPartials : TensorMap WeightCartesianInputs [R0,R0,R0,R0,R0,R0] :=
  tensorMap [f,ft,fx,ftt,ftx,fxx,_y,_L] => yieldTensors [f,ft,fx,ftt,ftx,fxx]

private abbrev WeightChainInputs := [R0,R0,R0,R0,R0,R0,Vec 3,Vec 3,Mat 3 3,Mat 3 3]

private def weightGradientPart (upper : Bool) : TensorMap WeightChainInputs [R0,Vec 3] :=
  tensorMap [f,ft,fx,_ftt,_ftx,_fxx,dt,dx,_ddt,_ddx] =>
    letTensor g : Vec 3 := ∑ᵀ (i) over [ft,fx,dt[i] as a,dx[i] as b] =>
      ft*a+fx*(if upper then b else -b);
    yieldTensors [f,g]

private def weightOuter : TensorMap [R0,Vec 3] [Mat 3 3] :=
  tensorMap [f,t] =>
    letTensor h : Mat 3 3 := ∑ᵀ (i,j) over [f,t[j] as a,t[i] as b] => f*a*b;
    yieldTensors [h]

private def weightTT : TensorMap WeightChainInputs [Mat 3 3] :=
  let take : TensorMap WeightChainInputs [R0,Vec 3] :=
    tensorMap [_f,_ft,_fx,ftt,_ftx,_fxx,dt,_dx,_ddt,_ddx] => yieldTensors [ftt,dt]
  take.pipeMaps weightOuter

private def weightXX : TensorMap WeightChainInputs [Mat 3 3] :=
  let take : TensorMap WeightChainInputs [R0,Vec 3] :=
    tensorMap [_f,_ft,_fx,_ftt,_ftx,fxx,_dt,dx,_ddt,_ddx] => yieldTensors [fxx,dx]
  take.pipeMaps weightOuter

private def weightTX (upper : Bool) : TensorMap WeightChainInputs [Mat 3 3] :=
  tensorMap [_f,_ft,_fx,_ftt,ftx,_fxx,dt,dx,_ddt,_ddx] =>
    letTensor h : Mat 3 3 := ∑ᵀ (i,j) over [ftx,dt[i] as a,dt[j] as b,dx[i] as c,dx[j] as d] =>
      ftx*(b*(if upper then c else -c)+(if upper then d else -d)*a);
    yieldTensors [h]

private def weightLinear (upper : Bool) : TensorMap WeightChainInputs [Mat 3 3] :=
  tensorMap [_f,ft,fx,_ftt,_ftx,_fxx,_dt,_dx,ddt,ddx] =>
    letTensor h : Mat 3 3 := ∑ᵀ (i,j) over [ft,fx,ddt[i,j] as a,ddx[i,j] as b] =>
      ft*a+fx*(if upper then b else -b);
    yieldTensors [h]

private def addWeightMatrix : TensorMap [Mat 3 3,Mat 3 3] [Mat 3 3] :=
  tensorMap [a,b] =>
    letTensor out : Mat 3 3 := ∑ᵀ (i,j) over [a[i,j] as u,b[i,j] as v] => u+v;
    yieldTensors [out]

private def addWeightParts (a b : TensorMap WeightChainInputs [Mat 3 3]) :
    TensorMap WeightChainInputs [Mat 3 3] :=
  (a.pairMaps b).pipeMaps addWeightMatrix

private def weightChain (upper : Bool) : TensorMap WeightChainInputs [R0,Vec 3,Mat 3 3] :=
  (weightGradientPart upper).pairMaps
    (addWeightParts (addWeightParts (addWeightParts weightTT (weightTX upper)) weightXX)
      (weightLinear upper))

/-- Apply the Cartesian chain rule to the six chart partials in the selected half. -/
def weightCartesianJet (upper : Bool) :
    TensorMap WeightCartesianInputs [R0,Vec 3,Mat 3 3] :=
  (weightPartials.pairMaps (weightGeometryInputs.pipeMaps chartGeometry)).pipeMaps (weightChain upper)

end AlpogeBuckmaster.Translation.WeightEnclosure
