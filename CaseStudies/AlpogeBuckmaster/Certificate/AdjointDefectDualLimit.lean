import Certificate.AdjointDefectDensity

namespace AlpogeBuckmaster.Translation.AdjointDefectEnclosure
open NumericalCertificates RealNode

abbrev ParameterSecantQuery (P : TensorTy) (k : ℕ) := [P,Vec k,R0,Vec 3,R0]

abbrev ParameterSecantTest (P : TensorTy) (k : ℕ) :=
  ParameterSecantQuery P k ++ [R0]

def scalarSecantMargin : TensorMap [R0,R0,R0] [R0] :=
  tensorMap [sq,charge,ε] =>
    letTensor margin : R0 := ∑ᵀ over [sq,charge,ε] => sq-charge+ε;
    yieldTensors [margin]

def radialSecantNorm : TensorMap [Vec 3,R0,R0] [R0,R0,R0] :=
  tensorMap [major,charge,ε] =>
    letTensor sq : R0 := ShiftEnclosure.normSq major;
    yieldTensors [sq,charge,ε]

def radialSecantComparison : TensorMap [Vec 3,R0,R0] [R0] :=
  radialSecantNorm.pipeMaps scalarSecantMargin

/-- Compare the weighted residual secant with the sample of the same
candidate's checked radial profile. -/
def radialSecantMargin (layout : EnergyLayout P m k)
    (program : TensorMap (ParameterSecantQuery P k) [Vec 3]) :
    TensorMap (ParameterSecantTest P k) [R0] :=
  let energy : TensorMap (ParameterSecantTest P k) [P,Vec k,R0,Vec 3] :=
    tensorMap [w,q,σ,y,_h,_ε] => yieldTensors [w,q,σ,y]
  let query : TensorMap (ParameterSecantTest P k) (ParameterSecantQuery P k) :=
    tensorMap [w,q,σ,y,h,_ε] => yieldTensors [w,q,σ,y,h]
  let point : TensorMap (ParameterSecantTest P k) [Vec 3] :=
    tensorMap [_w,_q,_σ,y,_h,_ε] => yieldTensors [y]
  let slack : TensorMap (ParameterSecantTest P k) [R0] :=
    tensorMap [_w,_q,_σ,_y,_h,ε] => yieldTensors [ε]
  let charge := (point.pairMaps (query.pipeMaps program)).pipeMaps weightedDensity
  ((energy.pipeMaps layout.sample).pairMaps (charge.pairMaps slack)).pipeMaps radialSecantComparison

end AlpogeBuckmaster.Translation.AdjointDefectEnclosure
