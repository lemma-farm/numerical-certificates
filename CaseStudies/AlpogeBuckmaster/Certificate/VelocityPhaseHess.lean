import Certificate.CartesianChartHess
import Certificate.CartesianPhaseHess

namespace AlpogeBuckmaster.Translation.ProfileKey
open NumericalCertificates RealNode

abbrev PhaseHessInputs := [C0,R0,R0,Vec 3,Vec 3,Vec 3,R0,R0]

private def phaseHessValues : TensorMap PhaseHessInputs [C0,R0,R0] :=
  tensorMap [z,slope,slopeT,_y,_v,_w,_r,_L] => yieldTensors [z,slope,slopeT]

private def phaseHessCartesian : TensorMap PhaseHessInputs [Vec 3,Vec 3,Vec 3,R0,R0] :=
  tensorMap [_z,_slope,_slopeT,y,v,w,r,L] => yieldTensors [y,v,w,r,L]

private def phaseHessLogRadius : TensorMap PhaseHessInputs [Vec 3,Vec 3,Vec 3,R0] :=
  tensorMap [_z,_slope,_slopeT,y,v,w,r,_L] => yieldTensors [y,v,w,r]

private def phaseHessAngular : TensorMap PhaseHessInputs [Vec 3,Vec 3,Vec 3] :=
  tensorMap [_z,_slope,_slopeT,y,v,w,_r,_L] => yieldTensors [y,v,w]

private def phaseHessChart : TensorMap PhaseHessInputs [R0] :=
  (phaseHessCartesian.pipeMaps cartesianChartHess).pipeMaps
    (tensorMap [tv,_xv,_tw,_xw,_tvw,_xvw] => yieldTensors [tv])

private def phaseHessGeometry : TensorMap PhaseHessInputs [R0,R0,R0,R0,R0,R0,R0] :=
  pairMaps (phaseHessAngular.pipeMaps cartesianAngularHess)
    (pairMaps (phaseHessLogRadius.pipeMaps cartesianLogRadiusHess) phaseHessChart)

private def phaseHessRates (m : ℤ) :
    TensorMap [C0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [C0,R0,R0,R0] :=
  let scalars : TensorMap [C0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [R0,R0,R0,R0,R0,R0,R0,R0,R0] :=
    tensorMap [_z,slope,slopeT,av,aw,avw,lv,lw,lvw,tv] =>
      yieldTensors [av,aw,avw,lv,lw,lvw,slope,slopeT,tv]
  let value : TensorMap [C0,R0,R0,R0,R0,R0,R0,R0,R0,R0] [C0] :=
    tensorMap [z,_slope,_slopeT,_av,_aw,_avw,_lv,_lw,_lvw,_tv] => yieldTensors [z]
  pairMaps value (scalars.pipeMaps (cartesianPhaseRates m))

/-- Assemble the phase jet from a decoded phase value, its scaled radial slope and
chart derivative, the Cartesian point and directions, the radius and chart length. -/
def phaseHessProgram (m : ℤ) : TensorMap PhaseHessInputs [C0,C0,C0,C0] :=
  (pairMaps phaseHessValues phaseHessGeometry).pipeMaps
    ((phaseHessRates m).pipeMaps cartesianPhaseHess)

end AlpogeBuckmaster.Translation.ProfileKey
