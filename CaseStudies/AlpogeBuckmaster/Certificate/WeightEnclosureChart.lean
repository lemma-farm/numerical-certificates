import Certificate.ChartBoundEvaluation
import Certificate.WeightEnclosureNorms
import Certificate.WeightEnclosureSpeed

namespace AlpogeBuckmaster.Translation.WeightEnclosure
open NumericalCertificates RealNode ComplexNode
open TensorMap (pipeMaps pairMaps)

/-- Evaluate the envelope at exactly the point where the reference field is
sampled. The source supplies weights, velocity, position, frame, and slack. -/
def chartSpeedInputs (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [CVec width,Vec 3,Vec 3,R0,R0]) :
    TensorMap Γ [Vec 3,Vec 3,R0,R0,R0] :=
  let point : TensorMap [CVec width,Vec 3,Vec 3,R0,R0] [CVec width,Vec 3] :=
    tensorMap [w,_W,y,_a,_ε] => yieldTensors [w,y]
  let drift : TensorMap [CVec width,Vec 3,Vec 3,R0,R0] [Vec 3,Vec 3,R0] :=
    tensorMap [_w,W,y,a,_ε] => yieldTensors [W,y,a]
  let slack : TensorMap [CVec width,Vec 3,Vec 3,R0,R0] [R0] :=
    tensorMap [_w,_W,_y,_a,ε] => yieldTensors [ε]
  pipeMaps source (pairMaps drift (pairMaps (pipeMaps point (chartBoundInput length b)) slack))

def chartAmplitudeInputs (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [CVec width,CVec n,Vec 3,R0]) : TensorMap Γ [CVec n,R0,R0] :=
  let point : TensorMap [CVec width,CVec n,Vec 3,R0] [CVec width,Vec 3] :=
    tensorMap [w,_V,y,_ε] => yieldTensors [w,y]
  let amplitude : TensorMap [CVec width,CVec n,Vec 3,R0] [CVec n] :=
    tensorMap [_w,V,_y,_ε] => yieldTensors [V]
  let slack : TensorMap [CVec width,CVec n,Vec 3,R0] [R0] :=
    tensorMap [_w,_V,_y,ε] => yieldTensors [ε]
  pipeMaps source (pairMaps amplitude (pairMaps (pipeMaps point (chartBoundInput length b)) slack))

/-- Read the reference at zero moving parameters and sample the chart
envelope at the same point. -/
def referenceSpeedInputs (s : ShiftEnclosure.Layout) (length : Fin width) (b : ChartBoundLayout width)
    (source : TensorMap Γ [ShiftEnclosure.Data s,CVec width,R0,Vec 3,R0,R0]) :
    TensorMap Γ [Vec 3,Vec 3,R0,R0,R0] :=
  let reference : TensorMap [ShiftEnclosure.Data s,CVec width,R0,Vec 3,R0,R0]
      [ShiftEnclosure.Data s,Vec s.chart.parameters,R0,Vec 3] :=
    tensorMap [shift,_w,σ,y,_a,_ε] =>
      letTensor zero : Vec s.chart.parameters := ∑ᵀ (i) over [] => 0;
      yieldTensors [shift,zero,σ,y]
  let retain : TensorMap [ShiftEnclosure.Data s,CVec width,R0,Vec 3,R0,R0]
      [Vec 3,R0,R0] :=
    tensorMap [_shift,_w,_σ,y,a,ε] => yieldTensors [y,a,ε]
  let weights : TensorMap [ShiftEnclosure.Data s,CVec width,R0,Vec 3,R0,R0] [CVec width] :=
    tensorMap [_shift,w,_σ,_y,_a,_ε] => yieldTensors [w]
  chartSpeedInputs length b (pipeMaps source (pairMaps weights
    (pairMaps (pipeMaps reference (ShiftEnclosure.referenceField s)) retain)))

end AlpogeBuckmaster.Translation.WeightEnclosure
