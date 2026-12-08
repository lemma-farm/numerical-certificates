import Certificate.WeightEnclosureNonnegative
import Certificate.ChartStepLookup

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode Splines
open TensorMap (pipeMaps pairMaps)

private def originSlopeTable (nt nx dt dx decay : ℕ) :
    TensorMap [Coeffs nt nx dt dx,Vec (nx+1)] [Vec 2,Vec (nx+1),Mat 1 nx,R0,R0] :=
  tensorMap [c,k] =>
    letTensor radial : Vec 2 := ∑ᵀ (i) over [] => 0;
    letTensor slope : Mat 1 nx := ∑ᵀ (i,j) over [c[a,b,p,q] as z] =>
      δ[a,0]*δ[j,b]*(δ[p,1]-Expr.toReal (.integer decay)*δ[p,0])*z.re;
    letTensor t : R0 := ∑ᵀ over [] => 0;
    letTensor x : R0 := ∑ᵀ over [] => 1;
    yieldTensors [radial,k,slope,t,x]

private def originArgs (s : ScalarBlock width) :
    TensorMap [CVec width,Vec 3] [Coeffs s.radial s.upper s.radialDegree s.upperDegree,Vec (s.upper+1)] :=
  let raw : TensorMap [CVec width,Vec 3] [CVec width,R0] :=
    tensorMap [w,_y] =>
      letTensor zero : R0 := ∑ᵀ over [] => 0;
      yieldTensors [w,zero]
  let select : TensorMap (ScalarInputs s)
      [Coeffs s.radial s.upper s.radialDegree s.upperDegree,Vec (s.upper+1)] :=
    tensorMap [_t,x,_l,c,_lc,_ε] => yieldTensors [c,x]
  raw.pipeMaps ((scalarArgs s).pipeMaps ((JoinedScalar.unpack s.radial s.upper s.lower
    s.radialDegree s.upperDegree s.lowerDegree).pipeMaps select))

private def originChartLength (length : Fin width) : TensorMap [CVec width,Vec 3] [R0] :=
  tensorMap [w,_y] =>
    letTensor L : R0 := CellRows.endpoint w length.val;
    yieldTensors [L]

private def originSlopeNorm : TensorMap [R0,R0] [R0] :=
  tensorMap [slope,L] =>
    letTensor result : R0 := ∑ᵀ over [slope,L] => |slope/L|;
    yieldTensors [result]

/-- At the origin, the scaled vertical slope uses precisely the constant
and linear radial coefficients in the selected upper column. -/
def packedOriginGradientBoundMap (length : Fin width) (s : ScalarBlock width) (decay : ℕ) :
    TensorMap [CVec width,Vec 3] [R0] :=
  let slope := (originArgs s).pipeMaps ((originSlopeTable s.radial s.upper
    s.radialDegree s.upperDegree decay).pipeMaps (stepLookup 1 s.upper))
  (slope.pairMaps (originChartLength length)).pipeMaps originSlopeNorm

end AlpogeBuckmaster.Translation.WeightEnclosure
