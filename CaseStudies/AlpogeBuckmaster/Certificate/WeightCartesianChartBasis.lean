import Certificate.CartesianChartHess
import Auxiliary.FourierReferenceTensor

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode
open private sumMaps from Auxiliary.FourierReferenceTensor

private abbrev ChartBasisArgs := [Vec 3,R0,R0]

private def chartBasisQuery (i j : Fin 3) : TensorMap ChartBasisArgs [Vec 3,Vec 3,Vec 3,R0,R0] :=
  tensorMap [y,r,L] =>
    letTensor v : Vec 3 := ∑ᵀ (a) over [] => δ[a,.integer i.val];
    letTensor w : Vec 3 := ∑ᵀ (a) over [] => δ[a,.integer j.val];
    yieldTensors [y,v,w,r,L]

private def chartBasisScatter (i j : Fin 3) :
    TensorMap [R0,R0,R0,R0,R0,R0] [CVec 9] :=
  tensorMap [_tv,_xv,_tw,_xw,ddt,ddx] =>
    letTensor out : CVec 9 := ∑ᵀ (a) over [ddt,ddx] =>
      Expr.pair ddt ddx * δ[a,.integer (3*i.val+j.val)];
    yieldTensors [out]

private def chartBasisTerm (i j : Fin 3) : TensorMap ChartBasisArgs [CVec 9] :=
  ((chartBasisQuery i j).pipeMaps ProfileKey.cartesianChartHess).pipeMaps (chartBasisScatter i j)

private def chartBasisFlat : TensorMap ChartBasisArgs [CVec 9] :=
  sumMaps (List.ofFn fun p : Fin 9 =>
    let (i,j) := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin 9).symm p
    chartBasisTerm i j)

private def chartBasisMatrices : TensorMap [CVec 9] [Mat 3 3,Mat 3 3] :=
  tensorMap [v] =>
    letTensor ddt : Mat 3 3 := ∑ᵀ (i,j) over [v[a] as x] => x.re * δ[3*i+j,a];
    letTensor ddx : Mat 3 3 := ∑ᵀ (i,j) over [v[a] as x] => x.im * δ[3*i+j,a];
    yieldTensors [ddt,ddx]

/-- Apply the same directional chart geometry to the nine Cartesian basis pairs. -/
def chartSecondBasis : TensorMap ChartBasisArgs [Mat 3 3,Mat 3 3] :=
  chartBasisFlat.pipeMaps chartBasisMatrices

end AlpogeBuckmaster.Translation.WeightEnclosure
