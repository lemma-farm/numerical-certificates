import Certificate.TreeGaugeKernel

namespace AlpogeBuckmaster.Translation.AssemblyRows
open NumericalCertificates RealNode ComplexNode
open TensorMap (pipeMaps)

def slackenedCosts : TensorMap [Vec 2, R0] [Vec 2] :=
  tensorMap [cost, ε] =>
    letTensor residual : Vec 2 := ∑ᵀ (i) over [cost[i], ε] => cost + ε;
    yieldTensors [residual]

/-- Subtract the Gram square of a supplied factor from the weight remainder. -/
def factorDifference (rows rank : ℕ) :
    TensorMap [CMat rows rows, CMat rank rows] [CMat rows rows] :=
  tensorMap [remainder, factor] =>
    letTensor gram : CMat rows rows :=
      ∑ᵀ (i,j) over [factor[k,i] as a, factor[k,j] as b] => Expr.pair a.re (-a.im) * b;
    letTensor difference : CMat rows rows :=
      ∑ᵀ (i,j) over [remainder[i,j] as a, gram[i,j] as b] => a - b;
    yieldTensors [difference]

def factorResidual (rows rank : ℕ) :
    TensorMap [CMat rows rows, CMat rank rows, R0] [Mat rows rows] :=
  let args : TensorMap [CMat rows rows, CMat rank rows, R0] [CMat rows rows, CMat rank rows] :=
    tensorMap [r, f, _ε] => yieldTensors [r, f]
  let slack : TensorMap [CMat rows rows, CMat rank rows, R0] [R0] :=
    tensorMap [_r, _f, ε] => yieldTensors [ε]
  pipeMaps (TensorMap.pairMaps (pipeMaps args (factorDifference rows rank)) slack)
    (TreeGauge.zeroEntries rows rows)

end AlpogeBuckmaster.Translation.AssemblyRows
